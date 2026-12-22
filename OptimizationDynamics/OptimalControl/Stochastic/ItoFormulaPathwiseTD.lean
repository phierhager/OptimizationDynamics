/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Probability.Ito.Analysis.LpMulIsometry
import OptimizationDynamics.Foundations.Probability.Ito.DriftProcessModification
public import OptimizationDynamics.Probability.ItoFormula
public import OptimizationDynamics.Probability.WienerItoProcess
import OptimizationDynamics.OptimalControl.Stochastic.ItoProduct
import OptimizationDynamics.Probability.WienerForwardEquation

/-!
# Pathwise Time-Dependent Itô Formula (`C^{1,2}`)

This module proves `wiener_ito_formula_td`, the pathwise time-dependent Itô formula for
`C^{1,2}` functions `V(t, x)` with bounded derivatives applied to any continuous predictable
`L²` Itô process `wienerItoProcess T x₀ β γ` on `[0, T]`, by combining
`wiener_ito_spatial_subinterval` with `L²`-martingale and `L¹`-drift convergence along uniform
time partitions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

private noncomputable def tdGrid (b_t : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  ⟨(k : ℝ) / n * (b_t : ℝ), by positivity⟩

private theorem tdGrid_zero (b_t : ℝ≥0) (n : ℕ) : tdGrid b_t n 0 = 0 := by
  apply NNReal.eq
  simp only [tdGrid, Nat.cast_zero, zero_div, zero_mul, NNReal.coe_zero]; rfl

private theorem tdGrid_last (b_t : ℝ≥0) {n : ℕ} (hn : 0 < n) : tdGrid b_t n n = b_t := by
  apply NNReal.eq; change (n : ℝ) / n * (b_t : ℝ) = b_t; simp [hn.ne']

private theorem tdGrid_mono (b_t : ℝ≥0) (n : ℕ) : Monotone (tdGrid b_t n) := by
  intro i j hij
  change (i : ℝ) / n * (b_t : ℝ) ≤ (j : ℝ) / n * (b_t : ℝ)
  gcongr

private theorem tdGrid_le_right (b_t : ℝ≥0) {n k : ℕ} (hk : k ≤ n) :
    tdGrid b_t n k ≤ b_t := by
  by_cases hn : n = 0
  · subst hn; simp [Nat.le_zero.mp hk, tdGrid_zero]
  · exact (tdGrid_mono b_t n hk).trans_eq (tdGrid_last b_t (Nat.pos_of_ne_zero hn))

private theorem tdGrid_Ioc_find (b_t : ℝ≥0) {n : ℕ} (hn : 0 < n) {r : ℝ≥0}
    (hr : r ∈ Set.Ioc 0 b_t) :
    ∃ k < n, r ∈ Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)) := by
  have hb_pos : 0 < (b_t : ℝ) := NNReal.coe_pos.mpr (lt_of_lt_of_le hr.1 hr.2)
  have hr_pos : 0 < (r : ℝ) := hr.1
  have hr_le : (r : ℝ) ≤ b_t := hr.2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let x : ℝ := (r : ℝ) * n / b_t
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ n := by
    rw [div_le_iff₀ hb_pos]
    nlinarith [hr_le]
  let m : ℕ := ⌈x⌉₊ - 1
  have hceil_pos : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx_pos
  have hceil_le : ⌈x⌉₊ ≤ n := Nat.ceil_le.mpr hx_le
  have hm_lt : m < n := lt_of_lt_of_le (Nat.sub_lt hceil_pos Nat.one_pos) hceil_le
  refine ⟨m, hm_lt, ?_, ?_⟩
  · have hm_lt_x : (m : ℝ) < x := by
      have : (m : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      rw [this]
      exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hx_pos.le)
    change (m : ℝ) / n * (b_t : ℝ) < r
    rw [div_mul_eq_mul_div, div_lt_iff₀ hn_pos]
    have hx' : (m : ℝ) * b_t < x * b_t := mul_lt_mul_of_pos_right hm_lt_x hb_pos
    simpa [x, div_mul_cancel₀ _ hb_pos.ne'] using hx'
  · have h_m1 : m + 1 = ⌈x⌉₊ := Nat.sub_add_cancel hceil_pos
    have hx_le_ceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    change (r : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / n * (b_t : ℝ)
    rw [h_m1, div_mul_eq_mul_div, le_div_iff₀ hn_pos]
    have hx' : x * b_t ≤ (⌈x⌉₊ : ℝ) * b_t := mul_le_mul_of_nonneg_right hx_le_ceil hb_pos.le
    simpa [x, div_mul_cancel₀ _ hb_pos.ne'] using hx'

private theorem tdGrid_Ioc_disjoint (b_t : ℝ≥0) (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    Disjoint (Set.Ioc (tdGrid b_t n k₁) (tdGrid b_t n (k₁ + 1)))
      (Set.Ioc (tdGrid b_t n k₂) (tdGrid b_t n (k₂ + 1))) := by
  rw [Set.disjoint_left]
  intro r h1 h2
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hle : tdGrid b_t n (k₁ + 1) ≤ tdGrid b_t n k₂ := tdGrid_mono b_t n hlt
    exact not_lt_of_ge (h1.2.trans hle) h2.1
  · have hle : tdGrid b_t n (k₂ + 1) ≤ tdGrid b_t n k₁ := tdGrid_mono b_t n hgt
    exact not_lt_of_ge (h2.2.trans hle) h1.1

private theorem tdGrid_strictMono {b_t : ℝ≥0} (hb : 0 < b_t) {n : ℕ} (hn : 0 < n) :
    StrictMono (tdGrid b_t n) := by
  intro i j hij
  change (i : ℝ) / n * (b_t : ℝ) < (j : ℝ) / n * (b_t : ℝ)
  have hb' : (0 : ℝ) < b_t := hb
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  gcongr

private theorem tdGrid_succ_sub (b_t : ℝ≥0) (n k : ℕ) :
    (tdGrid b_t n (k + 1) : ℝ) - (tdGrid b_t n k : ℝ) = (b_t : ℝ) / n := by
  change ((k + 1 : ℕ) : ℝ) / n * (b_t : ℝ) - (k : ℝ) / n * (b_t : ℝ) = (b_t : ℝ) / n
  rw [Nat.cast_add, Nat.cast_one]
  ring

private theorem wienerItoProcess_zero_time (T : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) :
    ∀ᵐ ω ∂wienerMeasure, wienerItoProcess T x₀ β γ 0 ω = x₀ := by
  have hd := MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod_eq_setIntegral
    T ContinuousMap.measurable_eval β (zero_le : (0 : ℝ≥0) ≤ T)
  have hm := wienerItoIntegralProcess_zero_time T γ
  filter_upwards [hd, hm] with ω hωd hωm
  have hd0 : wienerDriftProcess T β 0 ω = 0 := by
    change MathFin.ItoIntegralProcessContinuousModification.driftContinuousMod
      T ContinuousMap.measurable_eval β 0 ω = 0
    rw [hωd, Set.Ioc_self, setIntegral_empty]
  have hm0 : wienerItoIntegralProcess T γ 0 ω = 0 := hωm
  change x₀ + wienerDriftProcess T β 0 ω + wienerItoIntegralProcess T γ 0 ω = x₀
  rw [hd0, hm0, add_zero, add_zero]

private theorem td_band_approx_ae {T b_t : ℝ≥0} (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    (V_x : ℝ → ℝ → ℝ)
    (Γ : PredictableL2 wienerMeasure wienerFiltration T)
    (hΓ : ⇑Γ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ V_x (z.1 : ℝ) (wienerItoProcess T x₀ β γ z.1 z.2) * γ z)
    (Γslice : ℝ → PredictableL2 wienerMeasure wienerFiltration T)
    (hΓslice : ∀ t, ⇑(Γslice t) =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ V_x t (wienerItoProcess T x₀ β γ z.1 z.2) * γ z)
    {n : ℕ} (hn : 0 < n) :
    ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂(MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration),
      ((∑ k ∈ Finset.range n, wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
          (Γslice (tdGrid b_t n k : ℝ))) - wienerBandIntegrand T 0 b_t Γ) z =
        if _hz : z.1 ∈ Set.Ioc 0 b_t then
          ∑ k ∈ Finset.range n,
            (Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1))).indicator
              (fun r ↦ (V_x (tdGrid b_t n k : ℝ) (wienerItoProcess T x₀ β γ r z.2) -
                V_x (r : ℝ) (wienerItoProcess T x₀ β γ r z.2)) * γ z) z.1
        else 0 := by
  let X := wienerItoProcess T x₀ β γ
  let μT := MathFin.FilteredIto.CommonPredictable.trimMeasureT
    (μ := wienerMeasure) T wienerFiltration
  let Zn : PredictableL2 wienerMeasure wienerFiltration T :=
    ∑ k ∈ Finset.range n,
      wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1)) (Γslice (tdGrid b_t n k : ℝ))
  have h_all_cells : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂μT, ∀ k ∈ Finset.range n,
      ⇑(wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
        (Γslice (tdGrid b_t n k : ℝ))) z =
        (Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)) ×ˢ
          (Set.univ : Set C(ℝ≥0, ℝ))).indicator
          (fun w ↦ V_x (tdGrid b_t n k : ℝ) (X w.1 w.2) * γ w) z := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k ∈ Finset.range n
    · filter_upwards [wienerBandIntegrand_ae T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
          (tdGrid_mono b_t n (Nat.le_succ k)) (Γslice (tdGrid b_t n k : ℝ)),
        hΓslice (tdGrid b_t n k : ℝ)] with z hb_ae hg_ae _
      rw [hb_ae]
      by_cases hz : z ∈ Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)) ×ˢ
          (Set.univ : Set C(ℝ≥0, ℝ))
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hg_ae]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
    · exact ae_of_all _ fun _ hbad ↦ False.elim (hk hbad)
  have h_sum_lp : ⇑Zn =ᵐ[μT] fun z ↦ ∑ k ∈ Finset.range n,
      ⇑(wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
        (Γslice (tdGrid b_t n k : ℝ))) z := by
    dsimp only [Zn]
    induction (Finset.range n) using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 μT] with z hz
      simpa using hz
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (wienerBandIntegrand T (tdGrid b_t n a)
        (tdGrid b_t n (a + 1)) (Γslice (tdGrid b_t n a : ℝ)))
        (∑ x ∈ s, wienerBandIntegrand T (tdGrid b_t n x) (tdGrid b_t n (x + 1))
          (Γslice (tdGrid b_t n x : ℝ))), ih] with z hadd hih
      rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
  filter_upwards [Lp.coeFn_sub Zn (wienerBandIntegrand T 0 b_t Γ), h_sum_lp,
    h_all_cells, wienerBandIntegrand_ae T 0 b_t (zero_le : (0 : ℝ≥0) ≤ b_t) Γ, hΓ] with
    z hsub hsum hcells hband hg
  rw [hsub, Pi.sub_apply, hsum, hband]
  have hsum_cells : ∑ k ∈ Finset.range n,
      ⇑(wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
        (Γslice (tdGrid b_t n k : ℝ))) z =
      ∑ k ∈ Finset.range n,
        (Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1))).indicator
          (fun r ↦ V_x (tdGrid b_t n k : ℝ) (X r z.2) * γ z) z.1 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcells k hk]
    by_cases hzk : z.1 ∈ Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1))
    · have hmem : z ∈ Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)) ×ˢ
          (Set.univ : Set C(ℝ≥0, ℝ)) := ⟨hzk, trivial⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hzk]
    · have hnmem : z ∉ Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)) ×ˢ
          (Set.univ : Set C(ℝ≥0, ℝ)) := fun h ↦ hzk h.1
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hzk]
  rw [hsum_cells]
  by_cases hz : z.1 ∈ Set.Ioc 0 b_t
  · simp only [hz, ↓reduceDIte]
    have hzb : z ∈ Set.Ioc 0 b_t ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)) := ⟨hz, trivial⟩
    rw [Set.indicator_of_mem hzb, hg]
    obtain ⟨k₀, hk₀, hzk₀⟩ := tdGrid_Ioc_find b_t hn hz
    have h1 : ∑ k ∈ Finset.range n,
        (Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1))).indicator
          (fun r ↦ V_x (tdGrid b_t n k : ℝ) (X r z.2) * γ z) z.1 =
        V_x (tdGrid b_t n k₀ : ℝ) (X z.1 z.2) * γ z := by
      rw [Finset.sum_eq_single k₀]
      · exact Set.indicator_of_mem hzk₀ _
      · intro k _ hkne
        exact Set.indicator_of_notMem (Set.disjoint_right.mp (tdGrid_Ioc_disjoint b_t n hkne)
          hzk₀) _
      · intro hbad; exact False.elim (hbad (Finset.mem_range.mpr hk₀))
    have h2 : ∑ k ∈ Finset.range n,
        (Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1))).indicator
          (fun r ↦ (V_x (tdGrid b_t n k : ℝ) (X r z.2) - V_x (r : ℝ) (X r z.2)) * γ z) z.1 =
        (V_x (tdGrid b_t n k₀ : ℝ) (X z.1 z.2) - V_x (z.1 : ℝ) (X z.1 z.2)) * γ z := by
      rw [Finset.sum_eq_single k₀]
      · exact Set.indicator_of_mem hzk₀ _
      · intro k _ hkne
        exact Set.indicator_of_notMem (Set.disjoint_right.mp (tdGrid_Ioc_disjoint b_t n hkne)
          hzk₀) _
      · intro hbad; exact False.elim (hbad (Finset.mem_range.mpr hk₀))
    rw [h1, h2]; ring
  · simp only [hz, ↓reduceDIte]
    have hzb : z ∉ Set.Ioc 0 b_t ×ˢ (Set.univ : Set C(ℝ≥0, ℝ)) := fun h ↦ hz h.1
    rw [Set.indicator_of_notMem hzb, sub_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    apply Set.indicator_of_notMem
    intro hmem
    apply hz
    exact ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ tdGrid b_t n k) hmem.1,
      hmem.2.trans (tdGrid_le_right b_t (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))⟩

private theorem td_band_approx_tendsto {T b_t : ℝ≥0} (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {V_x : ℝ → ℝ → ℝ} (hVxc : Continuous (Function.uncurry V_x))
    {C₁ : ℝ} (hC₁ : ∀ t x, |V_x t x| ≤ C₁)
    (Γ : PredictableL2 wienerMeasure wienerFiltration T)
    (hΓ : ⇑Γ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ V_x (z.1 : ℝ) (wienerItoProcess T x₀ β γ z.1 z.2) * γ z)
    (Γslice : ℝ → PredictableL2 wienerMeasure wienerFiltration T)
    (hΓslice : ∀ t, ⇑(Γslice t) =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ V_x t (wienerItoProcess T x₀ β γ z.1 z.2) * γ z) :
    Tendsto (fun n : ℕ ↦
      ‖(∑ k ∈ Finset.range n, wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
        (Γslice (tdGrid b_t n k : ℝ))) - wienerBandIntegrand T 0 b_t Γ‖ ^ 2) atTop (𝓝 0) := by
  let X := wienerItoProcess T x₀ β γ
  let μP := (MathFin.FilteredIto.CommonPredictable.timeMeasureT T).prod wienerMeasure
  let Zn (n : ℕ) : PredictableL2 wienerMeasure wienerFiltration T :=
    ∑ k ∈ Finset.range n,
      wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1)) (Γslice (tdGrid b_t n k : ℝ))
  have hZn_ae (n : ℕ) (hn : 0 < n) :=
    td_band_approx_ae (b_t := b_t) x₀ β γ V_x Γ hΓ Γslice hΓslice hn
  have h_norm_eq (n : ℕ) :
      ‖Zn n - wienerBandIntegrand T 0 b_t Γ‖ ^ 2 =
        ∫ z : ℝ≥0 × C(ℝ≥0, ℝ), ((Zn n - wienerBandIntegrand T 0 b_t Γ) z) ^ 2 ∂μP := by
    rw [MathFin.lp_two_norm_sq]
    change ∫ z, ((Zn n - wienerBandIntegrand T 0 b_t Γ) z) ^ 2
        ∂(μP.trim wienerFiltration.predictable_le_prod) = _
    simpa using (integral_trim wienerFiltration.predictable_le_prod
      ((Lp.stronglyMeasurable (Zn n - wienerBandIntegrand T 0 b_t Γ)).pow 2)).symm
  let F : ℕ → ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun n z ↦ ((Zn n - wienerBandIntegrand T 0 b_t Γ) z) ^ 2
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) μP :=
    (((Lp.stronglyMeasurable _).mono wienerFiltration.predictable_le_prod).pow 2
      ).aestronglyMeasurable
  have hbound_int : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ 4 * C₁ ^ 2 * γ z ^ 2) μP :=
    (memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp γ)).integrable_sq.const_mul
      (4 * C₁ ^ 2)
  have hF_bound (n : ℕ) : ∀ᵐ z ∂μP, ‖F n z‖ ≤ 4 * C₁ ^ 2 * γ z ^ 2 := by
    by_cases hn : 0 < n
    · filter_upwards [ae_of_ae_trim wienerFiltration.predictable_le_prod (hZn_ae n hn)] with z hz
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hz]
      by_cases hzm : z.1 ∈ Set.Ioc 0 b_t
      · simp only [hzm, ↓reduceDIte]
        obtain ⟨k₀, hk₀, hzk₀⟩ := tdGrid_Ioc_find b_t hn hzm
        have hsum_eq : ∑ k ∈ Finset.range n,
            (Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1))).indicator
              (fun r ↦ (V_x (tdGrid b_t n k : ℝ) (X r z.2) - V_x (r : ℝ) (X r z.2)) * γ z)
              z.1 =
            (V_x (tdGrid b_t n k₀ : ℝ) (X z.1 z.2) - V_x (z.1 : ℝ) (X z.1 z.2)) * γ z := by
          rw [Finset.sum_eq_single k₀]
          · exact Set.indicator_of_mem hzk₀ _
          · intro k _ hkne
            exact Set.indicator_of_notMem (Set.disjoint_right.mp
              (tdGrid_Ioc_disjoint b_t n hkne) hzk₀) _
          · intro hbad; exact False.elim (hbad (Finset.mem_range.mpr hk₀))
        rw [hsum_eq, mul_pow]
        have hVx_diff : (V_x (tdGrid b_t n k₀ : ℝ) (X z.1 z.2) -
            V_x (z.1 : ℝ) (X z.1 z.2)) ^ 2 ≤ 4 * C₁ ^ 2 := by
          have h_abs : |V_x (tdGrid b_t n k₀ : ℝ) (X z.1 z.2) -
              V_x (z.1 : ℝ) (X z.1 z.2)| ≤ 2 * |C₁| := by
            calc |V_x (tdGrid b_t n k₀ : ℝ) (X z.1 z.2) - V_x (z.1 : ℝ) (X z.1 z.2)|
                ≤ |V_x (tdGrid b_t n k₀ : ℝ) (X z.1 z.2)| + |V_x (z.1 : ℝ) (X z.1 z.2)| :=
                  abs_sub _ _
              _ ≤ C₁ + C₁ := add_le_add (hC₁ _ _) (hC₁ _ _)
              _ ≤ |C₁| + |C₁| := add_le_add (le_abs_self C₁) (le_abs_self C₁)
              _ = 2 * |C₁| := by ring
          have hsq := pow_le_pow_left₀ (abs_nonneg _) h_abs 2
          rw [sq_abs] at hsq
          linarith [show (2 * |C₁|) ^ 2 = 4 * C₁ ^ 2 by rw [mul_pow, sq_abs]; norm_num]
        calc (V_x (tdGrid b_t n k₀ : ℝ) (X z.1 z.2) - V_x (z.1 : ℝ) (X z.1 z.2)) ^ 2 *
              γ z ^ 2 ≤ (4 * C₁ ^ 2) * γ z ^ 2 :=
            mul_le_mul_of_nonneg_right hVx_diff (sq_nonneg _)
          _ = 4 * C₁ ^ 2 * γ z ^ 2 := by ring
      · simp only [hzm, ↓reduceDIte, zero_pow two_ne_zero]
        have hC1_nn : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0 0)
        positivity
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      have hZ0 : Zn 0 = 0 := by simp [Zn]
      have h0 : ⇑(Zn 0 - wienerBandIntegrand T 0 b_t Γ) =ᵐ[μP]
          fun z ↦ -⇑(wienerBandIntegrand T 0 b_t Γ) z := by
        rw [hZ0, zero_sub]
        exact ae_of_ae_trim wienerFiltration.predictable_le_prod
          (Lp.coeFn_neg (wienerBandIntegrand T 0 b_t Γ))
      filter_upwards [h0, ae_of_ae_trim wienerFiltration.predictable_le_prod
          (wienerBandIntegrand_ae T 0 b_t (zero_le : (0 : ℝ≥0) ≤ b_t) Γ),
        ae_of_ae_trim wienerFiltration.predictable_le_prod hΓ] with z hz hband hg
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hz, neg_sq, hband]
      by_cases hzb : z ∈ Set.Ioc 0 b_t ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))
      · rw [Set.indicator_of_mem hzb, hg, mul_pow]
        have hVx_sq : V_x (z.1 : ℝ) (X z.1 z.2) ^ 2 ≤ 4 * C₁ ^ 2 := by
          have h1 : V_x (z.1 : ℝ) (X z.1 z.2) ^ 2 ≤ C₁ ^ 2 := by
            rw [← sq_abs (V_x (z.1 : ℝ) (X z.1 z.2))]
            exact pow_le_pow_left₀ (abs_nonneg _) (hC₁ _ _) 2
          nlinarith [sq_nonneg C₁]
        calc V_x (z.1 : ℝ) (X z.1 z.2) ^ 2 * γ z ^ 2 ≤ (4 * C₁ ^ 2) * γ z ^ 2 :=
            mul_le_mul_of_nonneg_right hVx_sq (sq_nonneg _)
          _ = 4 * C₁ ^ 2 * γ z ^ 2 := by ring
      · rw [Set.indicator_of_notMem hzb, zero_pow two_ne_zero]
        have hC1_nn : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0 0)
        positivity
  have hF_lim : ∀ᵐ z ∂μP, Tendsto (fun n ↦ F n z) atTop (𝓝 0) := by
    have h_all_zn : ∀ᵐ z ∂μP, ∀ n ≥ 1,
        (Zn n - wienerBandIntegrand T 0 b_t Γ) z =
          if _hz : z.1 ∈ Set.Ioc 0 b_t then
            ∑ k ∈ Finset.range n,
              (Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1))).indicator
                (fun r ↦ (V_x (tdGrid b_t n k : ℝ) (X r z.2) - V_x (r : ℝ) (X r z.2)) * γ z)
                z.1
          else 0 := by
      rw [ae_all_iff]
      intro n
      by_cases hn : 1 ≤ n
      · exact (ae_of_ae_trim wienerFiltration.predictable_le_prod (hZn_ae n hn)).mono
          fun z hz _ ↦ hz
      · exact ae_of_all _ fun z hbad ↦ False.elim (hn hbad)
    filter_upwards [h_all_zn] with z hz
    by_cases hzm : z.1 ∈ Set.Ioc 0 b_t
    · have h_cont_t : Continuous (fun t : ℝ ↦ V_x t (X z.1 z.2)) :=
        hVxc.comp (continuous_id.prodMk continuous_const)
      let k0 : ∀ n : ℕ, 1 ≤ n → ℕ :=
        fun n hn ↦ Classical.choose (tdGrid_Ioc_find b_t hn hzm)
      have hk0_lt (n : ℕ) (hn : 1 ≤ n) : k0 n hn < n :=
        (Classical.choose_spec (tdGrid_Ioc_find b_t hn hzm)).1
      have hzk0 (n : ℕ) (hn : 1 ≤ n) :
          z.1 ∈ Set.Ioc (tdGrid b_t n (k0 n hn)) (tdGrid b_t n (k0 n hn + 1)) :=
        (Classical.choose_spec (tdGrid_Ioc_find b_t hn hzm)).2
      have h_tk_tend : Tendsto (fun n : ℕ ↦
          if hn : 1 ≤ n then (tdGrid b_t n (k0 n hn) : ℝ) else 0) atTop (𝓝 (z.1 : ℝ)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          ((tendsto_const_nhds (x := (b_t : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        rw [eventually_atTop]
        refine ⟨1, fun n hn ↦ ?_⟩
        simp only [hn, ↓reduceDIte, Real.norm_eq_abs]
        have hlo : (tdGrid b_t n (k0 n hn) : ℝ) < z.1 := (hzk0 n hn).1
        have hhi : (z.1 : ℝ) ≤ tdGrid b_t n (k0 n hn + 1) := (hzk0 n hn).2
        have hstep := tdGrid_succ_sub b_t n (k0 n hn)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h_F_eq : ∀ᶠ n in atTop, F n z =
          ((V_x (if hn : 1 ≤ n then (tdGrid b_t n (k0 n hn) : ℝ) else 0) (X z.1 z.2) -
            V_x (z.1 : ℝ) (X z.1 z.2)) * γ z) ^ 2 := by
        rw [eventually_atTop]
        refine ⟨1, fun n hn ↦ ?_⟩
        dsimp only [F]
        rw [hz n hn]
        simp only [hzm, ↓reduceDIte, hn]
        have hsum_single : ∑ k ∈ Finset.range n,
            (Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1))).indicator
              (fun r ↦ (V_x (tdGrid b_t n k : ℝ) (X r z.2) - V_x (r : ℝ) (X r z.2)) * γ z)
              z.1 =
            (V_x (tdGrid b_t n (k0 n hn) : ℝ) (X z.1 z.2) -
              V_x (z.1 : ℝ) (X z.1 z.2)) * γ z := by
          rw [Finset.sum_eq_single (k0 n hn)]
          · exact Set.indicator_of_mem (hzk0 n hn) _
          · intro k _ hkne
            exact Set.indicator_of_notMem (Set.disjoint_right.mp
              (tdGrid_Ioc_disjoint b_t n hkne) (hzk0 n hn)) _
          · intro hbad; exact False.elim (hbad (Finset.mem_range.mpr (hk0_lt n hn)))
        rw [hsum_single]
      have h_tend0 : Tendsto (fun n : ℕ ↦
          ((V_x (if hn : 1 ≤ n then (tdGrid b_t n (k0 n hn) : ℝ) else 0) (X z.1 z.2) -
            V_x (z.1 : ℝ) (X z.1 z.2)) * γ z) ^ 2) atTop (𝓝 0) := by
        have hlim : Tendsto (fun n : ℕ ↦
            ((V_x (if hn : 1 ≤ n then (tdGrid b_t n (k0 n hn) : ℝ) else 0) (X z.1 z.2) -
              V_x (z.1 : ℝ) (X z.1 z.2)) * γ z) ^ 2) atTop
            (𝓝 (((V_x (z.1 : ℝ) (X z.1 z.2) - V_x (z.1 : ℝ) (X z.1 z.2)) * γ z) ^ 2)) :=
          ((((h_cont_t.tendsto (z.1 : ℝ)).comp h_tk_tend).sub tendsto_const_nhds).mul
            tendsto_const_nhds).pow 2
        simpa using hlim
      exact h_tend0.congr' (h_F_eq.mono fun _ h ↦ h.symm)
    · have h0 : ∀ᶠ n in atTop, F n z = 0 := by
        rw [eventually_atTop]
        refine ⟨1, fun n hn ↦ ?_⟩
        dsimp only [F]
        rw [hz n hn]
        simp [hzm]
      exact tendsto_const_nhds.congr' (h0.mono fun _ h ↦ h.symm)
  have h_zero_int : ∫ _z : ℝ≥0 × C(ℝ≥0, ℝ), (0 : ℝ) ∂μP = 0 := by simp
  have h_sq_tend : Tendsto (fun n ↦ ∫ z : ℝ≥0 × C(ℝ≥0, ℝ), F n z ∂μP) atTop (𝓝 0) := by
    rw [← h_zero_int]
    exact tendsto_integral_of_dominated_convergence (fun z ↦ 4 * C₁ ^ 2 * γ z ^ 2)
      hF_meas hbound_int hF_bound hF_lim
  exact h_sq_tend.congr fun n ↦ (h_norm_eq n).symm

private noncomputable def tdDriftApprox {T : ℝ≥0} (b_t : ℝ≥0) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) (V_t V_x V_xx : ℝ → ℝ → ℝ)
    (cMVT : ℕ → ℕ → ℝ) (ω : C(ℝ≥0, ℝ)) (n : ℕ) (s : ℝ≥0) : ℝ :=
  ∑ k ∈ Finset.range n,
    (Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1))).indicator
      (fun r ↦ V_t (cMVT n k) (wienerItoProcess T x₀ β γ (tdGrid b_t n (k + 1)) ω) +
        V_x (tdGrid b_t n k : ℝ) (wienerItoProcess T x₀ β γ r ω) * β (r, ω) +
        1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (wienerItoProcess T x₀ β γ r ω) * γ (r, ω) ^ 2)) s

private theorem td_pathwise_cell_int {T b_t : ℝ≥0} (hbT : b_t ≤ T) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) {V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hVxc : Continuous (Function.uncurry V_x)) (hVxxc : Continuous (Function.uncurry V_xx))
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t x, |V_t t x| ≤ C₀) (hC₁ : ∀ t x, |V_x t x| ≤ C₁) (hC₂ : ∀ t x, |V_xx t x| ≤ C₂)
    (cMVT : ℕ → ℕ → ℝ) (ω : C(ℝ≥0, ℝ))
    (hβω : Integrable (fun s ↦ |β (s, ω)|) (MathFin.FilteredIto.CommonPredictable.timeMeasureT T))
    (hγω : Integrable (fun s ↦ γ (s, ω) ^ 2)
      (MathFin.FilteredIto.CommonPredictable.timeMeasureT T))
    {n k : ℕ} (hk : k < n) :
    IntegrableOn (fun r ↦ V_t (cMVT n k) (wienerItoProcess T x₀ β γ (tdGrid b_t n (k + 1)) ω) +
        V_x (tdGrid b_t n k : ℝ) (wienerItoProcess T x₀ β γ r ω) * β (r, ω) +
        1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (wienerItoProcess T x₀ β γ r ω) * γ (r, ω) ^ 2))
      (Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1))) brownianTimeMeasure := by
  let X := wienerItoProcess T x₀ β γ
  have hX_pred := wienerItoProcess_predictable T x₀ β γ
  have hβ_Ioc : IntegrableOn (fun s ↦ |β (s, ω)|) (Set.Ioc 0 b_t) brownianTimeMeasure := by
    dsimp only [IntegrableOn]
    rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hbT]
    exact hβω.restrict
  have hγ_Ioc : IntegrableOn (fun s ↦ γ (s, ω) ^ 2) (Set.Ioc 0 b_t) brownianTimeMeasure := by
    dsimp only [IntegrableOn]
    rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hbT]
    exact hγω.restrict
  have hfin : IsFiniteMeasure (brownianTimeMeasure.restrict (Set.Ioc 0 b_t)) :=
    ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have h_bound_int : IntegrableOn (fun s ↦ |C₀| + |C₁| * |β (s, ω)| +
      1 / 2 * |C₂| * γ (s, ω) ^ 2) (Set.Ioc 0 b_t) brownianTimeMeasure :=
    ((integrable_const |C₀|).add (hβ_Ioc.const_mul |C₁|)).add (hγ_Ioc.const_mul (1 / 2 * |C₂|))
  have hX_sm : StronglyMeasurable (fun s ↦ X s ω) :=
    (((hX_pred.measurable.mono wienerFiltration.predictable_le_prod le_rfl).comp
      measurable_prodMk_right)).stronglyMeasurable
  have hβ_sm : StronglyMeasurable (fun s ↦ β (s, ω)) :=
    ((((Lp.stronglyMeasurable β).measurable.mono wienerFiltration.predictable_le_prod le_rfl).comp
      measurable_prodMk_right)).stronglyMeasurable
  have hγ_sm : StronglyMeasurable (fun s ↦ γ (s, ω)) :=
    ((((Lp.stronglyMeasurable γ).measurable.mono wienerFiltration.predictable_le_prod le_rfl).comp
      measurable_prodMk_right)).stronglyMeasurable
  have hsm : StronglyMeasurable (fun r ↦ V_t (cMVT n k) (X (tdGrid b_t n (k + 1)) ω) +
      V_x (tdGrid b_t n k : ℝ) (X r ω) * β (r, ω) +
      1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X r ω) * γ (r, ω) ^ 2)) :=
    (stronglyMeasurable_const.add (((hVxc.comp (continuous_const.prodMk
      continuous_id)).comp_stronglyMeasurable hX_sm).mul hβ_sm)).add
      (stronglyMeasurable_const.mul (((hVxxc.comp (continuous_const.prodMk
        continuous_id)).comp_stronglyMeasurable hX_sm).mul (hγ_sm.pow 2)))
  have hsub : Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)) ⊆ Set.Ioc 0 b_t := by
    intro r hr
    exact ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ tdGrid b_t n k) hr.1,
      hr.2.trans (tdGrid_le_right b_t (Nat.succ_le_of_lt hk))⟩
  refine (h_bound_int.mono_set hsub).mono' hsm.aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
  rw [Real.norm_eq_abs]
  have h0 : |V_t (cMVT n k) (X (tdGrid b_t n (k + 1)) ω)| ≤ |C₀| :=
    (hC₀ _ _).trans (le_abs_self C₀)
  have h1 : |V_x (tdGrid b_t n k : ℝ) (X r ω) * β (r, ω)| ≤ |C₁| * |β (r, ω)| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((hC₁ _ _).trans (le_abs_self C₁)) (abs_nonneg _)
  have h2 : |1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X r ω) * γ (r, ω) ^ 2)| ≤
      1 / 2 * |C₂| * γ (r, ω) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul,
      abs_of_nonneg (sq_nonneg (γ (r, ω)))]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ((hC₂ _ _).trans (le_abs_self C₂)) (sq_nonneg _))
      (by norm_num)).trans_eq (by ring)
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h0 h1)) h2)

private theorem td_pathwise_sum_eq {T b_t : ℝ≥0} (hbT : b_t ≤ T) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) {V V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hVxc : Continuous (Function.uncurry V_x)) (hVxxc : Continuous (Function.uncurry V_xx))
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t x, |V_t t x| ≤ C₀) (hC₁ : ∀ t x, |V_x t x| ≤ C₁) (hC₂ : ∀ t x, |V_xx t x| ≤ C₂)
    (Γslice : ℝ → PredictableL2 wienerMeasure wienerFiltration T)
    (cMVT : ℕ → ℕ → ℝ) (ω : C(ℝ≥0, ℝ))
    (hx0 : wienerItoProcess T x₀ β γ 0 ω = x₀)
    (hcMVT_eq : ∀ n : ℕ, 0 < n → ∀ k : ℕ,
      V (tdGrid b_t n (k + 1) : ℝ) (wienerItoProcess T x₀ β γ (tdGrid b_t n (k + 1)) ω) -
          V (tdGrid b_t n k : ℝ) (wienerItoProcess T x₀ β γ (tdGrid b_t n (k + 1)) ω) =
        V_t (cMVT n k) (wienerItoProcess T x₀ β γ (tdGrid b_t n (k + 1)) ω) *
          ((tdGrid b_t n (k + 1) : ℝ) - (tdGrid b_t n k : ℝ)))
    (hcells : ∀ n : ℕ, 0 < n → ∀ k < n,
      V (tdGrid b_t n k : ℝ) (wienerItoProcess T x₀ β γ (tdGrid b_t n (k + 1)) ω) -
          V (tdGrid b_t n k : ℝ) (wienerItoProcess T x₀ β γ (tdGrid b_t n k) ω) =
        wienerItoIntegral T
            (wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
              (Γslice (tdGrid b_t n k : ℝ))) ω +
          ∫ s in Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)),
            (V_x (tdGrid b_t n k : ℝ) (wienerItoProcess T x₀ β γ s ω) * β (s, ω) +
              1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (wienerItoProcess T x₀ β γ s ω) * γ (s, ω) ^ 2))
            ∂brownianTimeMeasure)
    (hsum_ito : ∀ n : ℕ,
      wienerItoIntegral T (∑ k ∈ Finset.range n,
        wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
          (Γslice (tdGrid b_t n k : ℝ))) ω =
        ∑ k ∈ Finset.range n, wienerItoIntegral T
          (wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
            (Γslice (tdGrid b_t n k : ℝ))) ω)
    (hβω : Integrable (fun s ↦ |β (s, ω)|) (MathFin.FilteredIto.CommonPredictable.timeMeasureT T))
    (hγω : Integrable (fun s ↦ γ (s, ω) ^ 2)
      (MathFin.FilteredIto.CommonPredictable.timeMeasureT T))
    {n : ℕ} (hn : 0 < n) :
    V (b_t : ℝ) (wienerItoProcess T x₀ β γ b_t ω) - V 0 x₀ =
      wienerItoIntegral T (∑ k ∈ Finset.range n,
        wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
          (Γslice (tdGrid b_t n k : ℝ))) ω +
        ∫ s in Set.Ioc 0 b_t, tdDriftApprox b_t x₀ β γ V_t V_x V_xx cMVT ω n s
          ∂brownianTimeMeasure := by
  let X := wienerItoProcess T x₀ β γ
  have h_tel : V (b_t : ℝ) (X b_t ω) - V 0 x₀ = ∑ k ∈ Finset.range n,
      (V (tdGrid b_t n (k + 1) : ℝ) (X (tdGrid b_t n (k + 1)) ω) -
        V (tdGrid b_t n k : ℝ) (X (tdGrid b_t n k) ω)) := by
    have hx0' : X 0 ω = x₀ := hx0
    rw [Finset.sum_range_sub (fun k ↦ V (tdGrid b_t n k : ℝ) (X (tdGrid b_t n k) ω)) n,
      tdGrid_last b_t hn, tdGrid_zero, NNReal.coe_zero, hx0']
  have h_each (k : ℕ) (hk : k < n) :
      V (tdGrid b_t n (k + 1) : ℝ) (X (tdGrid b_t n (k + 1)) ω) -
          V (tdGrid b_t n k : ℝ) (X (tdGrid b_t n k) ω) =
        wienerItoIntegral T (wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
          (Γslice (tdGrid b_t n k : ℝ))) ω +
        ∫ s in Set.Ioc 0 b_t,
          (Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1))).indicator
            (fun r ↦ V_t (cMVT n k) (X (tdGrid b_t n (k + 1)) ω) +
              V_x (tdGrid b_t n k : ℝ) (X r ω) * β (r, ω) +
              1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X r ω) * γ (r, ω) ^ 2)) s
          ∂brownianTimeMeasure := by
    have hsplit_V : V (tdGrid b_t n (k + 1) : ℝ) (X (tdGrid b_t n (k + 1)) ω) -
          V (tdGrid b_t n k : ℝ) (X (tdGrid b_t n k) ω) =
        (V (tdGrid b_t n (k + 1) : ℝ) (X (tdGrid b_t n (k + 1)) ω) -
          V (tdGrid b_t n k : ℝ) (X (tdGrid b_t n (k + 1)) ω)) +
        (V (tdGrid b_t n k : ℝ) (X (tdGrid b_t n (k + 1)) ω) -
          V (tdGrid b_t n k : ℝ) (X (tdGrid b_t n k) ω)) := by ring
    have ht_int : V (tdGrid b_t n (k + 1) : ℝ) (X (tdGrid b_t n (k + 1)) ω) -
          V (tdGrid b_t n k : ℝ) (X (tdGrid b_t n (k + 1)) ω) =
        ∫ _s in Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)),
          V_t (cMVT n k) (X (tdGrid b_t n (k + 1)) ω) ∂brownianTimeMeasure := by
      rw [hcMVT_eq n hn k, setIntegral_const, smul_eq_mul,
        Measure.real_def, MathFin.ItoIntegralL2.timeMeasure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
          (tdGrid_mono b_t n (Nat.le_succ k))))]
      ring
    have h_sub_Ioc : Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)) ⊆ Set.Ioc 0 b_t := by
      intro r hr
      exact ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ tdGrid b_t n k) hr.1,
        hr.2.trans (tdGrid_le_right b_t (Nat.succ_le_of_lt hk))⟩
    have h_ind_eq : ∫ s in Set.Ioc 0 b_t,
          (Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1))).indicator
            (fun r ↦ V_t (cMVT n k) (X (tdGrid b_t n (k + 1)) ω) +
              V_x (tdGrid b_t n k : ℝ) (X r ω) * β (r, ω) +
              1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X r ω) * γ (r, ω) ^ 2)) s
          ∂brownianTimeMeasure =
        ∫ r in Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)),
          (V_t (cMVT n k) (X (tdGrid b_t n (k + 1)) ω) +
            V_x (tdGrid b_t n k : ℝ) (X r ω) * β (r, ω) +
            1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X r ω) * γ (r, ω) ^ 2))
          ∂brownianTimeMeasure := by
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr h_sub_Ioc]
    have h_fin_cell : IsFiniteMeasure (brownianTimeMeasure.restrict
        (Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)))) :=
      ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    have hci := td_pathwise_cell_int hbT x₀ β γ hVxc hVxxc hC₀ hC₁ hC₂ cMVT ω hβω hγω hk
    have h_sp_int : IntegrableOn (fun r ↦ V_x (tdGrid b_t n k : ℝ) (X r ω) * β (r, ω) +
          1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X r ω) * γ (r, ω) ^ 2))
        (Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1))) brownianTimeMeasure := by
      have h_eq : (fun r ↦ V_x (tdGrid b_t n k : ℝ) (X r ω) * β (r, ω) +
            1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X r ω) * γ (r, ω) ^ 2)) =
          fun r ↦ (V_t (cMVT n k) (X (tdGrid b_t n (k + 1)) ω) +
            V_x (tdGrid b_t n k : ℝ) (X r ω) * β (r, ω) +
            1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X r ω) * γ (r, ω) ^ 2)) -
            V_t (cMVT n k) (X (tdGrid b_t n (k + 1)) ω) := by
        ext r; ring
      rw [h_eq]
      exact hci.sub (integrable_const _)
    have h_add_int : ∫ r in Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)),
          (V_t (cMVT n k) (X (tdGrid b_t n (k + 1)) ω) +
            V_x (tdGrid b_t n k : ℝ) (X r ω) * β (r, ω) +
            1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X r ω) * γ (r, ω) ^ 2))
          ∂brownianTimeMeasure =
        (∫ _r in Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)),
          V_t (cMVT n k) (X (tdGrid b_t n (k + 1)) ω) ∂brownianTimeMeasure) +
        ∫ r in Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)),
          (V_x (tdGrid b_t n k : ℝ) (X r ω) * β (r, ω) +
            1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X r ω) * γ (r, ω) ^ 2))
          ∂brownianTimeMeasure := by
      have hrw : (fun r ↦ V_t (cMVT n k) (X (tdGrid b_t n (k + 1)) ω) +
            V_x (tdGrid b_t n k : ℝ) (X r ω) * β (r, ω) +
            1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X r ω) * γ (r, ω) ^ 2)) =
          fun r ↦ V_t (cMVT n k) (X (tdGrid b_t n (k + 1)) ω) +
            (V_x (tdGrid b_t n k : ℝ) (X r ω) * β (r, ω) +
              1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X r ω) * γ (r, ω) ^ 2)) := by
        ext r; ring
      rw [hrw]
      exact integral_add (integrable_const _) h_sp_int
    rw [hsplit_V, ht_int, hcells n hn k hk, h_ind_eq, h_add_int]
    ring
  change V (b_t : ℝ) (X b_t ω) - V 0 x₀ = _ + ∫ s in Set.Ioc 0 b_t,
    tdDriftApprox b_t x₀ β γ V_t V_x V_xx cMVT ω n s ∂brownianTimeMeasure
  rw [h_tel, Finset.sum_congr rfl (fun k hk ↦ h_each k (Finset.mem_range.mp hk)),
    Finset.sum_add_distrib, ← hsum_ito n, ← integral_finsetSum]
  · rfl
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    have h_sub_Ioc : Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)) ⊆ Set.Ioc 0 b_t := by
      intro r hr
      exact ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ tdGrid b_t n k) hr.1,
        hr.2.trans (tdGrid_le_right b_t (Nat.succ_le_of_lt hk'))⟩
    rw [integrable_indicator_iff measurableSet_Ioc]
    dsimp only [IntegrableOn]
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr h_sub_Ioc]
    exact td_pathwise_cell_int hbT x₀ β γ hVxc hVxxc hC₀ hC₁ hC₂ cMVT ω hβω hγω hk'

private theorem td_pathwise_drift_tendsto {T b_t : ℝ≥0} (hbT : b_t ≤ T) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T) {V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hVtc : Continuous (Function.uncurry V_t)) (hVxc : Continuous (Function.uncurry V_x))
    (hVxxc : Continuous (Function.uncurry V_xx))
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t x, |V_t t x| ≤ C₀) (hC₁ : ∀ t x, |V_x t x| ≤ C₁) (hC₂ : ∀ t x, |V_xx t x| ≤ C₂)
    (cMVT : ℕ → ℕ → ℝ) (ω : C(ℝ≥0, ℝ))
    (hxcont : ContinuousOn (fun t ↦ wienerItoProcess T x₀ β γ t ω) (Set.Icc 0 T))
    (hcMVT_mem : ∀ n : ℕ, 0 < n → ∀ k : ℕ,
      cMVT n k ∈ Set.Ioo (tdGrid b_t n k : ℝ) (tdGrid b_t n (k + 1) : ℝ))
    (hβω : Integrable (fun s ↦ |β (s, ω)|) (MathFin.FilteredIto.CommonPredictable.timeMeasureT T))
    (hγω : Integrable (fun s ↦ γ (s, ω) ^ 2)
      (MathFin.FilteredIto.CommonPredictable.timeMeasureT T)) :
    Tendsto (fun n ↦ ∫ s in Set.Ioc 0 b_t,
      tdDriftApprox b_t x₀ β γ V_t V_x V_xx cMVT ω n s ∂brownianTimeMeasure)
      atTop (𝓝 (∫ s in Set.Ioc 0 b_t,
        (V_t (s : ℝ) (wienerItoProcess T x₀ β γ s ω) +
          V_x (s : ℝ) (wienerItoProcess T x₀ β γ s ω) * β (s, ω) +
          1 / 2 * (V_xx (s : ℝ) (wienerItoProcess T x₀ β γ s ω) * γ (s, ω) ^ 2))
        ∂brownianTimeMeasure)) := by
  let X := wienerItoProcess T x₀ β γ
  have hX_pred := wienerItoProcess_predictable T x₀ β γ
  have hβ_Ioc : IntegrableOn (fun s ↦ |β (s, ω)|) (Set.Ioc 0 b_t) brownianTimeMeasure := by
    dsimp only [IntegrableOn]
    rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hbT]
    exact hβω.restrict
  have hγ_Ioc : IntegrableOn (fun s ↦ γ (s, ω) ^ 2) (Set.Ioc 0 b_t) brownianTimeMeasure := by
    dsimp only [IntegrableOn]
    rw [← MathFin.FilteredIto.timeMeasureT_restrict_Ioc T hbT]
    exact hγω.restrict
  have hfin : IsFiniteMeasure (brownianTimeMeasure.restrict (Set.Ioc 0 b_t)) :=
    ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have h_bound_int : IntegrableOn (fun s ↦ |C₀| + |C₁| * |β (s, ω)| +
      1 / 2 * |C₂| * γ (s, ω) ^ 2) (Set.Ioc 0 b_t) brownianTimeMeasure :=
    ((integrable_const |C₀|).add (hβ_Ioc.const_mul |C₁|)).add (hγ_Ioc.const_mul (1 / 2 * |C₂|))
  have hX_sm : StronglyMeasurable (fun s ↦ X s ω) :=
    (((hX_pred.measurable.mono wienerFiltration.predictable_le_prod le_rfl).comp
      measurable_prodMk_right)).stronglyMeasurable
  have hβ_sm : StronglyMeasurable (fun s ↦ β (s, ω)) :=
    ((((Lp.stronglyMeasurable β).measurable.mono wienerFiltration.predictable_le_prod le_rfl).comp
      measurable_prodMk_right)).stronglyMeasurable
  have hγ_sm : StronglyMeasurable (fun s ↦ γ (s, ω)) :=
    ((((Lp.stronglyMeasurable γ).measurable.mono wienerFiltration.predictable_le_prod le_rfl).comp
      measurable_prodMk_right)).stronglyMeasurable
  let G_lim : ℝ≥0 → ℝ := fun s ↦
    V_t (s : ℝ) (X s ω) + V_x (s : ℝ) (X s ω) * β (s, ω) +
      1 / 2 * (V_xx (s : ℝ) (X s ω) * γ (s, ω) ^ 2)
  have hG_meas (n : ℕ) : AEStronglyMeasurable (tdDriftApprox b_t x₀ β γ V_t V_x V_xx cMVT ω n)
      (brownianTimeMeasure.restrict (Set.Ioc 0 b_t)) := by
    have hfn : tdDriftApprox b_t x₀ β γ V_t V_x V_xx cMVT ω n =
        ∑ k ∈ Finset.range n, fun r : ℝ≥0 ↦
          (Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1))).indicator
            (fun r ↦ V_t (cMVT n k) (X (tdGrid b_t n (k + 1)) ω) +
              V_x (tdGrid b_t n k : ℝ) (X r ω) * β (r, ω) +
              1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X r ω) * γ (r, ω) ^ 2)) r := by
      ext r; simp only [tdDriftApprox, Finset.sum_apply]; rfl
    rw [hfn]
    refine (Finset.stronglyMeasurable_sum (Finset.range n) fun k _ ↦ ?_).aestronglyMeasurable
    have hsm_k : StronglyMeasurable (fun r : ℝ≥0 ↦
        V_t (cMVT n k) (X (tdGrid b_t n (k + 1)) ω) +
          V_x (tdGrid b_t n k : ℝ) (X r ω) * β (r, ω) +
          1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X r ω) * γ (r, ω) ^ 2)) := by
      have h1 : StronglyMeasurable (fun r : ℝ≥0 ↦ V_x (tdGrid b_t n k : ℝ) (X r ω)) :=
        (hVxc.comp (continuous_const.prodMk (continuous_id : Continuous (fun y : ℝ ↦ y)))
          ).comp_stronglyMeasurable hX_sm
      have h2 : StronglyMeasurable (fun r : ℝ≥0 ↦ V_xx (tdGrid b_t n k : ℝ) (X r ω)) :=
        (hVxxc.comp (continuous_const.prodMk (continuous_id : Continuous (fun y : ℝ ↦ y)))
          ).comp_stronglyMeasurable hX_sm
      exact ((stronglyMeasurable_const.add (h1.mul hβ_sm)).add
        (stronglyMeasurable_const.mul (h2.mul (hγ_sm.pow 2))))
    exact hsm_k.indicator measurableSet_Ioc
  have hG_bound (n : ℕ) : ∀ᵐ s ∂(brownianTimeMeasure.restrict (Set.Ioc 0 b_t)),
      ‖tdDriftApprox b_t x₀ β γ V_t V_x V_xx cMVT ω n s‖ ≤
        |C₀| + |C₁| * |β (s, ω)| + 1 / 2 * |C₂| * γ (s, ω) ^ 2 := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_)
    by_cases hn : 0 < n
    · obtain ⟨k₀, hk₀, hsk₀⟩ := tdGrid_Ioc_find b_t hn hs
      dsimp only [tdDriftApprox]
      have hsum_single : ∑ k ∈ Finset.range n,
          (Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1))).indicator
            (fun r ↦ V_t (cMVT n k) (X (tdGrid b_t n (k + 1)) ω) +
              V_x (tdGrid b_t n k : ℝ) (X r ω) * β (r, ω) +
              1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X r ω) * γ (r, ω) ^ 2)) s =
          V_t (cMVT n k₀) (X (tdGrid b_t n (k₀ + 1)) ω) +
            V_x (tdGrid b_t n k₀ : ℝ) (X s ω) * β (s, ω) +
            1 / 2 * (V_xx (tdGrid b_t n k₀ : ℝ) (X s ω) * γ (s, ω) ^ 2) := by
        rw [Finset.sum_eq_single k₀]
        · exact Set.indicator_of_mem hsk₀ _
        · intro k _ hkne
          exact Set.indicator_of_notMem (Set.disjoint_right.mp (tdGrid_Ioc_disjoint b_t n hkne)
            hsk₀) _
        · intro hbad; exact False.elim (hbad (Finset.mem_range.mpr hk₀))
      rw [hsum_single, Real.norm_eq_abs]
      have h0 : |V_t (cMVT n k₀) (X (tdGrid b_t n (k₀ + 1)) ω)| ≤ |C₀| :=
        (hC₀ _ _).trans (le_abs_self C₀)
      have h1 : |V_x (tdGrid b_t n k₀ : ℝ) (X s ω) * β (s, ω)| ≤ |C₁| * |β (s, ω)| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((hC₁ _ _).trans (le_abs_self C₁))
          (abs_nonneg _)
      have h2 : |1 / 2 * (V_xx (tdGrid b_t n k₀ : ℝ) (X s ω) * γ (s, ω) ^ 2)| ≤
          1 / 2 * |C₂| * γ (s, ω) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul,
          abs_of_nonneg (sq_nonneg (γ (s, ω)))]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((hC₂ _ _).trans (le_abs_self C₂)) (sq_nonneg _))
          (by norm_num)).trans_eq (by ring)
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h0 h1)) h2)
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      dsimp only [tdDriftApprox]
      simp only [Finset.range_zero, one_div, Finset.sum_empty, norm_zero]
      positivity
  have hG_lim : ∀ᵐ s ∂(brownianTimeMeasure.restrict (Set.Ioc 0 b_t)),
      Tendsto (fun n ↦ tdDriftApprox b_t x₀ β γ V_t V_x V_xx cMVT ω n s) atTop (𝓝 (G_lim s)) := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_)
    let k0 : ∀ n : ℕ, 1 ≤ n → ℕ := fun n hn ↦ Classical.choose (tdGrid_Ioc_find b_t hn hs)
    have hk0_lt (n : ℕ) (hn : 1 ≤ n) : k0 n hn < n :=
      (Classical.choose_spec (tdGrid_Ioc_find b_t hn hs)).1
    have hsk0 (n : ℕ) (hn : 1 ≤ n) :
        s ∈ Set.Ioc (tdGrid b_t n (k0 n hn)) (tdGrid b_t n (k0 n hn + 1)) :=
      (Classical.choose_spec (tdGrid_Ioc_find b_t hn hs)).2
    have h_tk_tend : Tendsto (fun n : ℕ ↦
        if hn : 1 ≤ n then (tdGrid b_t n (k0 n hn) : ℝ) else 0) atTop (𝓝 (s : ℝ)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        ((tendsto_const_nhds (x := (b_t : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      rw [eventually_atTop]
      refine ⟨1, fun n hn ↦ ?_⟩
      simp only [hn, ↓reduceDIte, Real.norm_eq_abs]
      have hlo : (tdGrid b_t n (k0 n hn) : ℝ) < s := (hsk0 n hn).1
      have hhi : (s : ℝ) ≤ tdGrid b_t n (k0 n hn + 1) := (hsk0 n hn).2
      have hstep := tdGrid_succ_sub b_t n (k0 n hn)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h_tk1_tend : Tendsto (fun n : ℕ ↦
        if hn : 1 ≤ n then tdGrid b_t n (k0 n hn + 1) else 0) atTop (𝓝 s) := by
      have hcoe : Tendsto (fun n : ℕ ↦
          ((if hn : 1 ≤ n then tdGrid b_t n (k0 n hn + 1) else 0 : ℝ≥0) : ℝ))
          atTop (𝓝 (s : ℝ)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          ((tendsto_const_nhds (x := (b_t : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        rw [eventually_atTop]
        refine ⟨1, fun n hn ↦ ?_⟩
        simp only [hn, ↓reduceDIte, Real.norm_eq_abs]
        have hlo : (tdGrid b_t n (k0 n hn) : ℝ) < s := (hsk0 n hn).1
        have hhi : (s : ℝ) ≤ tdGrid b_t n (k0 n hn + 1) := (hsk0 n hn).2
        have hstep := tdGrid_succ_sub b_t n (k0 n hn)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact NNReal.tendsto_coe.mp hcoe
    have h_cmvt_tend : Tendsto (fun n : ℕ ↦
        if hn : 1 ≤ n then cMVT n (k0 n hn) else 0) atTop (𝓝 (s : ℝ)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        ((tendsto_const_nhds (x := (b_t : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      rw [eventually_atTop]
      refine ⟨1, fun n hn ↦ ?_⟩
      simp only [hn, ↓reduceDIte, Real.norm_eq_abs]
      have hmem := hcMVT_mem n hn (k0 n hn)
      have hlo : (tdGrid b_t n (k0 n hn) : ℝ) < s := (hsk0 n hn).1
      have hhi : (s : ℝ) ≤ tdGrid b_t n (k0 n hn + 1) := (hsk0 n hn).2
      have hstep := tdGrid_succ_sub b_t n (k0 n hn)
      exact abs_le.mpr ⟨by linarith [hmem.1, hmem.2], by linarith [hmem.1, hmem.2]⟩
    have h_X_tend : Tendsto (fun n : ℕ ↦
        X (if hn : 1 ≤ n then tdGrid b_t n (k0 n hn + 1) else 0) ω) atTop (𝓝 (X s ω)) := by
      have hsIcc : s ∈ Set.Icc (0 : ℝ≥0) T := ⟨zero_le, hs.2.trans hbT⟩
      have h_within : Tendsto (fun t ↦ X t ω) (𝓝[Set.Icc (0 : ℝ≥0) T] s) (𝓝 (X s ω)) :=
        hxcont.continuousWithinAt hsIcc
      refine h_within.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_tk1_tend ?_)
      rw [eventually_atTop]
      refine ⟨1, fun n hn ↦ ?_⟩
      simp only [hn, ↓reduceDIte]
      exact ⟨zero_le, (tdGrid_le_right b_t (Nat.succ_le_of_lt (hk0_lt n hn))).trans hbT⟩
    have h_lim_raw : Tendsto (fun n : ℕ ↦
        V_t (if hn : 1 ≤ n then cMVT n (k0 n hn) else 0)
            (X (if hn : 1 ≤ n then tdGrid b_t n (k0 n hn + 1) else 0) ω) +
          V_x (if hn : 1 ≤ n then (tdGrid b_t n (k0 n hn) : ℝ) else 0) (X s ω) * β (s, ω) +
          1 / 2 * (V_xx (if hn : 1 ≤ n then (tdGrid b_t n (k0 n hn) : ℝ) else 0)
            (X s ω) * γ (s, ω) ^ 2)) atTop (𝓝 (G_lim s)) := by
      have ht1 : Tendsto (fun n : ℕ ↦
          V_t (if hn : 1 ≤ n then cMVT n (k0 n hn) else 0)
            (X (if hn : 1 ≤ n then tdGrid b_t n (k0 n hn + 1) else 0) ω))
          atTop (𝓝 (V_t (s : ℝ) (X s ω))) := by
        change Tendsto (fun n ↦ Function.uncurry V_t
          ((if hn : 1 ≤ n then cMVT n (k0 n hn) else 0),
            X (if hn : 1 ≤ n then tdGrid b_t n (k0 n hn + 1) else 0) ω))
          atTop (𝓝 (Function.uncurry V_t ((s : ℝ), X s ω)))
        exact (hVtc.tendsto ((s : ℝ), X s ω)).comp (h_cmvt_tend.prodMk_nhds h_X_tend)
      have hx1 : Tendsto (fun n : ℕ ↦
          V_x (if hn : 1 ≤ n then (tdGrid b_t n (k0 n hn) : ℝ) else 0) (X s ω))
          atTop (𝓝 (V_x (s : ℝ) (X s ω))) := by
        change Tendsto (fun n ↦ Function.uncurry V_x
          ((if hn : 1 ≤ n then (tdGrid b_t n (k0 n hn) : ℝ) else 0), X s ω))
          atTop (𝓝 (Function.uncurry V_x ((s : ℝ), X s ω)))
        exact (hVxc.tendsto ((s : ℝ), X s ω)).comp
          (h_tk_tend.prodMk_nhds (tendsto_const_nhds (x := X s ω)))
      have hxx1 : Tendsto (fun n : ℕ ↦
          V_xx (if hn : 1 ≤ n then (tdGrid b_t n (k0 n hn) : ℝ) else 0) (X s ω))
          atTop (𝓝 (V_xx (s : ℝ) (X s ω))) := by
        change Tendsto (fun n ↦ Function.uncurry V_xx
          ((if hn : 1 ≤ n then (tdGrid b_t n (k0 n hn) : ℝ) else 0), X s ω))
          atTop (𝓝 (Function.uncurry V_xx ((s : ℝ), X s ω)))
        exact (hVxxc.tendsto ((s : ℝ), X s ω)).comp
          (h_tk_tend.prodMk_nhds (tendsto_const_nhds (x := X s ω)))
      exact (ht1.add (hx1.mul tendsto_const_nhds)).add
        (tendsto_const_nhds.mul (hxx1.mul tendsto_const_nhds))
    refine h_lim_raw.congr' (Eventually.mono (eventually_ge_atTop 1) fun n hn ↦ ?_)
    dsimp only [tdDriftApprox, X]
    simp only [hn, ↓reduceDIte]
    rw [Finset.sum_eq_single (k0 n hn)]
    · symm
      exact Set.indicator_of_mem (hsk0 n hn) (fun r ↦
        V_t (cMVT n (k0 n hn)) (wienerItoProcess T x₀ β γ (tdGrid b_t n (k0 n hn + 1)) ω) +
          V_x (tdGrid b_t n (k0 n hn) : ℝ) (wienerItoProcess T x₀ β γ r ω) * β (r, ω) +
          1 / 2 * (V_xx (tdGrid b_t n (k0 n hn) : ℝ) (wienerItoProcess T x₀ β γ r ω) *
            γ (r, ω) ^ 2))
    · intro k _ hkne
      exact Set.indicator_of_notMem (Set.disjoint_right.mp
        (tdGrid_Ioc_disjoint b_t n hkne) (hsk0 n hn)) _
    · intro hbad; exact False.elim (hbad (Finset.mem_range.mpr (hk0_lt n hn)))
  exact tendsto_integral_of_dominated_convergence
    (fun s ↦ |C₀| + |C₁| * |β (s, ω)| + 1 / 2 * |C₂| * γ (s, ω) ^ 2)
    hG_meas h_bound_int hG_bound hG_lim

private theorem td_pathwise_cell_limit {T b_t : ℝ≥0} (hb_pos : 0 < b_t) (hbT : b_t ≤ T)
    (x₀ : ℝ) (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {V V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hVt : ∀ t x, HasDerivAt (fun s ↦ V s x) (V_t t x) t)
    (hVtc : Continuous (Function.uncurry V_t))
    (hVxc : Continuous (Function.uncurry V_x))
    (hVxxc : Continuous (Function.uncurry V_xx))
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t x, |V_t t x| ≤ C₀) (hC₁ : ∀ t x, |V_x t x| ≤ C₁) (hC₂ : ∀ t x, |V_xx t x| ≤ C₂)
    (Γ : PredictableL2 wienerMeasure wienerFiltration T)
    (Γslice : ℝ → PredictableL2 wienerMeasure wienerFiltration T)
    (ns : ℕ → ℕ) (hns_mono : StrictMono ns) (ω : C(ℝ≥0, ℝ))
    (hx0 : wienerItoProcess T x₀ β γ 0 ω = x₀)
    (hxcont : ContinuousOn (fun t ↦ wienerItoProcess T x₀ β γ t ω) (Set.Icc 0 T))
    (hcells : ∀ n : ℕ, 0 < n → ∀ k < n,
      V (tdGrid b_t n k : ℝ) (wienerItoProcess T x₀ β γ (tdGrid b_t n (k + 1)) ω) -
          V (tdGrid b_t n k : ℝ) (wienerItoProcess T x₀ β γ (tdGrid b_t n k) ω) =
        wienerItoIntegral T
            (wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
              (Γslice (tdGrid b_t n k : ℝ))) ω +
          ∫ s in Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)),
            (V_x (tdGrid b_t n k : ℝ) (wienerItoProcess T x₀ β γ s ω) * β (s, ω) +
              1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (wienerItoProcess T x₀ β γ s ω) * γ (s, ω) ^ 2))
            ∂brownianTimeMeasure)
    (hsum_ito : ∀ n : ℕ,
      wienerItoIntegral T (∑ k ∈ Finset.range n,
        wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
          (Γslice (tdGrid b_t n k : ℝ))) ω =
        ∑ k ∈ Finset.range n, wienerItoIntegral T
          (wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
            (Γslice (tdGrid b_t n k : ℝ))) ω)
    (hns_lim : Tendsto (fun m ↦ wienerItoIntegral T (∑ k ∈ Finset.range (ns m),
      wienerBandIntegrand T (tdGrid b_t (ns m) k) (tdGrid b_t (ns m) (k + 1))
        (Γslice (tdGrid b_t (ns m) k : ℝ))) ω)
      atTop (𝓝 (wienerItoIntegral T (wienerBandIntegrand T 0 b_t Γ) ω)))
    (hmod : wienerItoIntegralProcess T Γ b_t ω =
      wienerItoIntegral T (wienerBandIntegrand T 0 b_t Γ) ω)
    (hβω : Integrable (fun s ↦ |β (s, ω)|) (MathFin.FilteredIto.CommonPredictable.timeMeasureT T))
    (hγω : Integrable (fun s ↦ γ (s, ω) ^ 2)
      (MathFin.FilteredIto.CommonPredictable.timeMeasureT T)) :
    V (b_t : ℝ) (wienerItoProcess T x₀ β γ b_t ω) - V 0 x₀ =
      wienerItoIntegralProcess T Γ b_t ω +
        ∫ s in Set.Ioc 0 b_t,
          (V_t (s : ℝ) (wienerItoProcess T x₀ β γ s ω) +
            V_x (s : ℝ) (wienerItoProcess T x₀ β γ s ω) * β (s, ω) +
            1 / 2 * (V_xx (s : ℝ) (wienerItoProcess T x₀ β γ s ω) * γ (s, ω) ^ 2))
          ∂brownianTimeMeasure := by
  let X := wienerItoProcess T x₀ β γ
  have h_mvt : ∀ (n : ℕ) (hn : 0 < n) (k : ℕ), ∃ c : ℝ,
      V (tdGrid b_t n (k + 1) : ℝ) (X (tdGrid b_t n (k + 1)) ω) -
          V (tdGrid b_t n k : ℝ) (X (tdGrid b_t n (k + 1)) ω) =
        V_t c (X (tdGrid b_t n (k + 1)) ω) *
          ((tdGrid b_t n (k + 1) : ℝ) - (tdGrid b_t n k : ℝ)) ∧
      c ∈ Set.Ioo (tdGrid b_t n k : ℝ) (tdGrid b_t n (k + 1) : ℝ) := by
    intro n hn k
    have hlt : (tdGrid b_t n k : ℝ) < tdGrid b_t n (k + 1) :=
      tdGrid_strictMono hb_pos hn (Nat.lt_succ_self k)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ V s (X (tdGrid b_t n (k + 1)) ω))
      (fun s ↦ V_t s (X (tdGrid b_t n (k + 1)) ω)) hlt
      (fun s _ ↦ (hVt s _).continuousAt.continuousWithinAt)
      (fun s _ ↦ hVt s _)
    have hsub_ne : (tdGrid b_t n (k + 1) : ℝ) - (tdGrid b_t n k : ℝ) ≠ 0 := sub_ne_zero.mpr hlt.ne'
    refine ⟨c, ?_, hc⟩
    rw [hslope, div_mul_cancel₀ _ hsub_ne]
  let cMVT : ℕ → ℕ → ℝ := fun n k ↦
    if hn : 0 < n then Classical.choose (h_mvt n hn k) else 0
  have hcMVT_eq (n : ℕ) (hn : 0 < n) (k : ℕ) :
      V (tdGrid b_t n (k + 1) : ℝ) (X (tdGrid b_t n (k + 1)) ω) -
          V (tdGrid b_t n k : ℝ) (X (tdGrid b_t n (k + 1)) ω) =
        V_t (cMVT n k) (X (tdGrid b_t n (k + 1)) ω) *
          ((tdGrid b_t n (k + 1) : ℝ) - (tdGrid b_t n k : ℝ)) := by
    dsimp only [cMVT]; simp only [hn, ↓reduceDIte]
    exact (Classical.choose_spec (h_mvt n hn k)).1
  have hcMVT_mem (n : ℕ) (hn : 0 < n) (k : ℕ) :
      cMVT n k ∈ Set.Ioo (tdGrid b_t n k : ℝ) (tdGrid b_t n (k + 1) : ℝ) := by
    dsimp only [cMVT]; simp only [hn, ↓reduceDIte]
    exact (Classical.choose_spec (h_mvt n hn k)).2
  have h_sum (n : ℕ) (hn : 0 < n) := td_pathwise_sum_eq hbT x₀ β γ hVxc hVxxc hC₀ hC₁ hC₂
    Γslice cMVT ω hx0 hcMVT_eq hcells hsum_ito hβω hγω hn
  have hG_tend := td_pathwise_drift_tendsto hbT x₀ β γ hVtc hVxc hVxxc hC₀ hC₁ hC₂ cMVT ω
    hxcont hcMVT_mem hβω hγω
  have h_sub_const : ∀ᶠ m in atTop,
      wienerItoIntegral T (∑ k ∈ Finset.range (ns m),
        wienerBandIntegrand T (tdGrid b_t (ns m) k) (tdGrid b_t (ns m) (k + 1))
          (Γslice (tdGrid b_t (ns m) k : ℝ))) ω +
        ∫ s in Set.Ioc 0 b_t,
          tdDriftApprox b_t x₀ β γ V_t V_x V_xx cMVT ω (ns m) s ∂brownianTimeMeasure =
      V (b_t : ℝ) (X b_t ω) - V 0 x₀ :=
    (hns_mono.tendsto_atTop.eventually_ge_atTop 1).mono fun m hm ↦ (h_sum (ns m) hm).symm
  have h_sub_tend : Tendsto (fun m ↦
      wienerItoIntegral T (∑ k ∈ Finset.range (ns m),
        wienerBandIntegrand T (tdGrid b_t (ns m) k) (tdGrid b_t (ns m) (k + 1))
          (Γslice (tdGrid b_t (ns m) k : ℝ))) ω +
        ∫ s in Set.Ioc 0 b_t,
          tdDriftApprox b_t x₀ β γ V_t V_x V_xx cMVT ω (ns m) s ∂brownianTimeMeasure)
      atTop (𝓝 (wienerItoIntegral T (wienerBandIntegrand T 0 b_t Γ) ω +
        ∫ s in Set.Ioc 0 b_t,
          (V_t (s : ℝ) (X s ω) + V_x (s : ℝ) (X s ω) * β (s, ω) +
            1 / 2 * (V_xx (s : ℝ) (X s ω) * γ (s, ω) ^ 2))
          ∂brownianTimeMeasure)) :=
    hns_lim.add (hG_tend.comp hns_mono.tendsto_atTop)
  have h_sub_const_tend : Tendsto (fun m ↦
      wienerItoIntegral T (∑ k ∈ Finset.range (ns m),
        wienerBandIntegrand T (tdGrid b_t (ns m) k) (tdGrid b_t (ns m) (k + 1))
          (Γslice (tdGrid b_t (ns m) k : ℝ))) ω +
        ∫ s in Set.Ioc 0 b_t,
          tdDriftApprox b_t x₀ β γ V_t V_x V_xx cMVT ω (ns m) s ∂brownianTimeMeasure)
      atTop (𝓝 (V (b_t : ℝ) (X b_t ω) - V 0 x₀)) :=
    tendsto_const_nhds.congr' (h_sub_const.mono fun _ h ↦ h.symm)
  have h_fin := tendsto_nhds_unique h_sub_const_tend h_sub_tend
  rw [← hmod] at h_fin
  exact h_fin

/-- **Pathwise time-dependent Itô formula** for `C^{1,2}` functions with bounded derivatives
applied to any continuous predictable `L²` Itô process `wienerItoProcess T x₀ β γ`. -/
theorem wiener_ito_formula_td {T b_t : ℝ≥0} (hbT : b_t ≤ T) (x₀ : ℝ)
    (β γ : PredictableL2 wienerMeasure wienerFiltration T)
    {V V_t V_x V_xx : ℝ → ℝ → ℝ}
    (hVt : ∀ t x, HasDerivAt (fun s ↦ V s x) (V_t t x) t)
    (hVx : ∀ t x, HasDerivAt (fun y ↦ V t y) (V_x t x) x)
    (hVxx : ∀ t x, HasDerivAt (fun y ↦ V_x t y) (V_xx t x) x)
    (hVtc : Continuous (Function.uncurry V_t))
    (hVxc : Continuous (Function.uncurry V_x))
    (hVxxc : Continuous (Function.uncurry V_xx))
    {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ t x, |V_t t x| ≤ C₀) (hC₁ : ∀ t x, |V_x t x| ≤ C₁) (hC₂ : ∀ t x, |V_xx t x| ≤ C₂)
    (Γ : PredictableL2 wienerMeasure wienerFiltration T)
    (hΓ : ⇑Γ =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ V_x (z.1 : ℝ) (wienerItoProcess T x₀ β γ z.1 z.2) * γ z) :
    (fun ω ↦ V (b_t : ℝ) (wienerItoProcess T x₀ β γ b_t ω) - V 0 x₀) =ᵐ[wienerMeasure]
      fun ω ↦ wienerItoIntegralProcess T Γ b_t ω +
        ∫ s in Set.Ioc 0 b_t,
          (V_t (s : ℝ) (wienerItoProcess T x₀ β γ s ω) +
            V_x (s : ℝ) (wienerItoProcess T x₀ β γ s ω) * β (s, ω) +
            1 / 2 * (V_xx (s : ℝ) (wienerItoProcess T x₀ β γ s ω) * γ (s, ω) ^ 2))
          ∂brownianTimeMeasure := by
  let X := wienerItoProcess T x₀ β γ
  have hX_pred := wienerItoProcess_predictable T x₀ β γ
  by_cases hb0 : b_t = 0
  · subst hb0
    have hX0 := wienerItoProcess_zero_time T x₀ β γ
    have hM0 := wienerItoIntegralProcess_zero_time T Γ
    filter_upwards [hX0, hM0] with ω hx0 hm0
    have hM0' : wienerItoIntegralProcess T Γ 0 ω = 0 := hm0
    have hX0' : X 0 ω = x₀ := hx0
    change V 0 (X 0 ω) - V 0 x₀ = _
    rw [hX0', sub_self]
    simp [hM0']
  have hb_pos : 0 < b_t := pos_iff_ne_zero.mpr hb0
  have mkΓ (t : ℝ) : ∃ Γt : PredictableL2 wienerMeasure wienerFiltration T,
      ⇑Γt =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
        (μ := wienerMeasure) T wienerFiltration]
        fun z ↦ V_x t (X z.1 z.2) * γ z := by
    have h_sm : StronglyMeasurable[wienerFiltration.predictable]
        (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ V_x t (X z.1 z.2) * γ z) :=
      ((hVxc.comp (continuous_const.prodMk continuous_id)).comp_stronglyMeasurable hX_pred).mul
        (Lp.stronglyMeasurable γ)
    have h_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ V_x t (X z.1 z.2) * γ z) 2
        (MathFin.FilteredIto.CommonPredictable.trimMeasureT
          (μ := wienerMeasure) T wienerFiltration) := by
      refine ((Lp.memLp γ).abs.const_mul |C₁|).mono' h_sm.aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hC₁ _ _).trans (le_abs_self C₁)) (abs_nonneg _)
    exact ⟨h_mem.toLp _, h_mem.coeFn_toLp⟩
  choose Γslice hΓslice using mkΓ
  have h_cell (n : ℕ) (_hn : 0 < n) (k : ℕ) (hk : k < n) :
      (fun ω ↦ V (tdGrid b_t n k : ℝ) (X (tdGrid b_t n (k + 1)) ω) -
        V (tdGrid b_t n k : ℝ) (X (tdGrid b_t n k) ω)) =ᵐ[wienerMeasure]
      fun ω ↦ wienerItoIntegral T
          (wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
            (Γslice (tdGrid b_t n k : ℝ))) ω +
        ∫ s in Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)),
          (V_x (tdGrid b_t n k : ℝ) (X s ω) * β (s, ω) +
            1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X s ω) * γ (s, ω) ^ 2))
          ∂brownianTimeMeasure :=
    wiener_ito_spatial_subinterval (tdGrid_mono b_t n (Nat.le_succ k))
      ((tdGrid_le_right b_t (Nat.succ_le_of_lt hk)).trans hbT) x₀ β γ
      (hVx _) (hVxx _) (hVxxc.comp (continuous_const.prodMk continuous_id))
      (hC₁ _) (hC₂ _) (Γslice _) (hΓslice _)
  let Zn (n : ℕ) : PredictableL2 wienerMeasure wienerFiltration T :=
    ∑ k ∈ Finset.range n,
      wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1)) (Γslice (tdGrid b_t n k : ℝ))
  have hZn_tend : Tendsto (fun n ↦ ‖Zn n - wienerBandIntegrand T 0 b_t Γ‖ ^ 2) atTop (𝓝 0) :=
    td_band_approx_tendsto x₀ β γ hVxc hC₁ Γ hΓ Γslice hΓslice
  have hI_tend : Tendsto (fun n ↦ wienerItoIntegral T (Zn n)) atTop
      (𝓝 (wienerItoIntegral T (wienerBandIntegrand T 0 b_t Γ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : (fun n ↦ ‖wienerItoIntegral T (Zn n) -
        wienerItoIntegral T (wienerBandIntegrand T 0 b_t Γ)‖) =
        fun n ↦ Real.sqrt (‖Zn n - wienerBandIntegrand T 0 b_t Γ‖ ^ 2) := by
      ext n
      rw [← map_sub, wienerItoIntegral_norm, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm_eq]
    change Tendsto ((fun x ↦ Real.sqrt x) ∘ fun n ↦ ‖Zn n - wienerBandIntegrand T 0 b_t Γ‖ ^ 2)
      atTop (𝓝 0)
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hZn_tend
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hI_tend).exists_seq_tendsto_ae
  have h_all_cells_ω : ∀ᵐ ω ∂wienerMeasure, ∀ n : ℕ, 0 < n → ∀ k < n,
      V (tdGrid b_t n k : ℝ) (X (tdGrid b_t n (k + 1)) ω) -
          V (tdGrid b_t n k : ℝ) (X (tdGrid b_t n k) ω) =
        wienerItoIntegral T
            (wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
              (Γslice (tdGrid b_t n k : ℝ))) ω +
          ∫ s in Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)),
            (V_x (tdGrid b_t n k : ℝ) (X s ω) * β (s, ω) +
              1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X s ω) * γ (s, ω) ^ 2))
            ∂brownianTimeMeasure := by
    rw [ae_all_iff]; intro n
    by_cases hn : 0 < n
    · have hk : ∀ᵐ ω ∂wienerMeasure, ∀ k < n,
          V (tdGrid b_t n k : ℝ) (X (tdGrid b_t n (k + 1)) ω) -
              V (tdGrid b_t n k : ℝ) (X (tdGrid b_t n k) ω) =
            wienerItoIntegral T
                (wienerBandIntegrand T (tdGrid b_t n k) (tdGrid b_t n (k + 1))
                  (Γslice (tdGrid b_t n k : ℝ))) ω +
              ∫ s in Set.Ioc (tdGrid b_t n k) (tdGrid b_t n (k + 1)),
                (V_x (tdGrid b_t n k : ℝ) (X s ω) * β (s, ω) +
                  1 / 2 * (V_xx (tdGrid b_t n k : ℝ) (X s ω) * γ (s, ω) ^ 2))
                ∂brownianTimeMeasure := by
        rw [ae_all_iff]; intro k
        by_cases hkn : k < n
        · exact (h_cell n hn k hkn).mono fun ω h _ ↦ h
        · exact ae_of_all _ fun _ hbad ↦ False.elim (hkn hbad)
      exact hk.mono fun ω h _ k hkn ↦ h k hkn
    · exact ae_of_all _ fun _ hbad ↦ False.elim (hn hbad)
  have h_sum_ito_ω : ∀ᵐ ω ∂wienerMeasure, ∀ n : ℕ,
      wienerItoIntegral T (Zn n) ω =
        ∑ k ∈ Finset.range n,
          wienerItoIntegral T (wienerBandIntegrand T (tdGrid b_t n k)
            (tdGrid b_t n (k + 1)) (Γslice (tdGrid b_t n k : ℝ))) ω := by
    rw [ae_all_iff]; intro n
    have hZn_map : wienerItoIntegral T (Zn n) = ∑ k ∈ Finset.range n,
        wienerItoIntegral T (wienerBandIntegrand T (tdGrid b_t n k)
          (tdGrid b_t n (k + 1)) (Γslice (tdGrid b_t n k : ℝ))) :=
      map_sum (wienerItoIntegral T) _ _
    have h_sum_lp : ⇑(∑ k ∈ Finset.range n,
        wienerItoIntegral T (wienerBandIntegrand T (tdGrid b_t n k)
          (tdGrid b_t n (k + 1)) (Γslice (tdGrid b_t n k : ℝ)))) =ᵐ[wienerMeasure]
        fun ω ↦ ∑ k ∈ Finset.range n,
          wienerItoIntegral T (wienerBandIntegrand T (tdGrid b_t n k)
            (tdGrid b_t n (k + 1)) (Γslice (tdGrid b_t n k : ℝ))) ω := by
      induction (Finset.range n) using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 wienerMeasure] with ω hω
        rw [Finset.sum_empty, Finset.sum_empty]
        exact hω
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (wienerItoIntegral T (wienerBandIntegrand T
            (tdGrid b_t n a) (tdGrid b_t n (a + 1)) (Γslice (tdGrid b_t n a : ℝ))))
          (∑ x ∈ s, wienerItoIntegral T (wienerBandIntegrand T
            (tdGrid b_t n x) (tdGrid b_t n (x + 1)) (Γslice (tdGrid b_t n x : ℝ)))), ih]
          with ω hadd hih
        rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
    filter_upwards [h_sum_lp] with ω hω
    rw [hZn_map]
    exact hω
  have hβ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp β)
  have hγ_mem := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp γ)
  have hβ_slice := (hβ_mem.integrable one_le_two).abs.prod_left_ae
  have hγ_slice := hγ_mem.integrable_sq.prod_left_ae
  have h_ito_mod : wienerItoIntegralProcess T Γ b_t =ᵐ[wienerMeasure]
      wienerItoIntegral T (wienerBandIntegrand T 0 b_t Γ) := by
    filter_upwards [wienerItoIntegralProcess_modification T Γ hbT] with ω hω
    rw [hω, wienerItoIntegralAt_eq_band hbT Γ]
  filter_upwards [wienerItoProcess_zero_time T x₀ β γ, wienerItoProcess_continuousOn T x₀ β γ,
    h_all_cells_ω, h_sum_ito_ω, hns_ae, h_ito_mod, hβ_slice, hγ_slice] with
    ω hx0 hxcont hcells hsum_ito hns_lim hmod hβω hγω
  exact td_pathwise_cell_limit hb_pos hbT x₀ β γ hVt hVtc hVxc hVxxc hC₀ hC₁ hC₂
    Γ Γslice ns hns_mono ω hx0 hxcont hcells hsum_ito hns_lim hmod hβω hγω

end OptimizationDynamics.OptimalControl.Stochastic
