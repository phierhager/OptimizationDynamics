/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimCyclingControl
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.FiniteMeasureCauchySchwarz
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Banach-Valued Chattering Averaging Lemma (`16.07`)

This module proves `chattering_integral_l2_bound`: for any Banach-valued jointly continuous,
uniformly Lipschitz-in-state, linear-growth integrand `F : ℝ≥0 → MultiState d → U → E`, any
relaxed control `κ`, and any `L²`-bounded, `L²`-time-continuous strongly predictable state process
`Xκ`, there exists a predictable cycling strict control `u` achieving
`∀ t ≤ T, 𝔼‖∫_{(0, t]} (F(s, Xκ_s, u_s) - ∫ F(s, Xκ_s, a) dκ(s)) ds‖² < ε`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

/-! ### Part 2: Chattering `L²` averaging lemma for Banach-valued integrands -/

section ChatteringAvg

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ}
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]

private lemma sq_sub_le_one_of_Icc {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    (a - b) ^ 2 ≤ 1 := by
  have habs : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rwa [sq_abs, one_pow] at this

/-- Uniform finite-partition weights induced by a relaxed control `κ` and disjoint Borel cells
`cells : Fin p → Set U`. -/
def relaxedCellWeight {U_set : Set U} (κ : MultidimRelaxedControl ℱ U U_set)
    {p : ℕ} (cells : Fin p → Set U) (i : Fin p) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (κ.kernel (t, ω) (cells i)).toReal

omit [IsProbabilityMeasure μ] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [BorelSpace U] [SecondCountableTopology U] in
theorem relaxedCellWeight_isStronglyPredictable {U_set : Set U}
    (κ : MultidimRelaxedControl ℱ U U_set) {p : ℕ} {cells : Fin p → Set U}
    (hmeas : ∀ i, MeasurableSet (cells i)) (i : Fin p) :
    IsStronglyPredictable ℱ (relaxedCellWeight κ cells i) := by
  have hm : Measurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ κ.kernel z (cells i)) :=
    Kernel.measurable_coe κ.kernel (hmeas i)
  exact (ENNReal.measurable_toReal.comp hm).stronglyMeasurable
omit [IsProbabilityMeasure μ] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [BorelSpace U] [SecondCountableTopology U] in
theorem relaxedCellWeight_bounds {U_set : Set U}
    (κ : MultidimRelaxedControl ℱ U U_set) {p : ℕ} (cells : Fin p → Set U)
    (i : Fin p) (t : ℝ≥0) (ω : Ω) :
    0 ≤ relaxedCellWeight κ cells i t ω ∧ relaxedCellWeight κ cells i t ω ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hle : κ.kernel (t, ω) (cells i) ≤ 1 := prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
omit [IsProbabilityMeasure μ] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [BorelSpace U] [SecondCountableTopology U] in
theorem relaxedCellWeight_sum_eq_one {U_set : Set U}
    (κ : MultidimRelaxedControl ℱ U U_set) {p : ℕ} {cells : Fin p → Set U}
    (hmeas : ∀ i, MeasurableSet (cells i))
    (hdisj : Pairwise fun i j ↦ Disjoint (cells i) (cells j))
    (hunion : (⋃ i, cells i) = U_set) (t : ℝ≥0) (ω : Ω) :
    ∑ i : Fin p, relaxedCellWeight κ cells i t ω = 1 := by
  unfold relaxedCellWeight
  have hfin (i : Fin p) : κ.kernel (t, ω) (cells i) ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.toReal_sum (fun i _ ↦ hfin i)]
  have hsum : ∑ i : Fin p, κ.kernel (t, ω) (cells i) = κ.kernel (t, ω) (⋃ i, cells i) := by
    rw [measure_iUnion hdisj hmeas, tsum_fintype]
  rw [hsum, hunion]
  have hcompl : κ.kernel (t, ω) U_setᶜ = 0 := ae_iff.mp (κ.supported_on t ω)
  have hU_eq : κ.kernel (t, ω) U_set = 1 := by
    have hsplit : κ.kernel (t, ω) U_set + κ.kernel (t, ω) U_setᶜ = κ.kernel (t, ω) Set.univ := by
      rw [← measure_union disjoint_compl_right (hunion ▸ MeasurableSet.iUnion hmeas).compl,
        Set.union_compl_self]
    rw [hcompl, add_zero, measure_univ] at hsplit
    exact hsplit
  rw [hU_eq, ENNReal.toReal_one]

set_option maxHeartbeats 1200000 in
-- the single cell-partition proof assembles four `L²` estimates inside one elaboration
/-- **Banach-valued chattering averaging lemma:** for any jointly continuous, uniformly
`LF`-Lipschitz-in-state, linear-growth integrand `F : ℝ≥0 → MultiState d → U → E`, any relaxed
control `κ` on compact nonempty `U_set`, and any strongly predictable `L²`-bounded,
`L²`-time-continuous state process `Xκ`, for every `ε > 0` there exists a predictable cycling
strict control `u` (built from a finite partition of `U_set` and shifted cell-averaged weights on
a uniform grid `t_k = k T / N`) such that
`∀ t ≤ T, 𝔼‖∫_{(0, t]} (F(s, Xκ_s, u_s) - ∫ F(s, Xκ_s, a) dκ(s)) ds‖² < ε`. -/
theorem chattering_integral_l2_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : ℝ≥0) {U_set : Set U} (hUc : IsCompact U_set) (hUne : U_set.Nonempty)
    (F : ℝ≥0 → MultiState d → U → E) {LF : ℝ≥0} {MF : ℝ} (hMF : 0 ≤ MF)
    (hF_cont : Continuous (fun q : (ℝ≥0 × MultiState d) × U ↦ F q.1.1 q.1.2 q.2))
    (hF_lip : ∀ t a, LipschitzWith LF (fun x ↦ F t x a))
    (hF_bd : ∀ t ≤ T, ∀ a ∈ U_set, ‖F t 0 a‖ ≤ MF)
    (κ : MultidimRelaxedControl ℱ U U_set)
    {Xκ : ℝ≥0 → Ω → MultiState d} (hX_pred : IsStronglyPredictable ℱ Xκ)
    {MX Cinc : ℝ} (hMX : 0 ≤ MX) (hCinc : 0 ≤ Cinc)
    (hX_mom : ∀ t ≤ T, ∫ ω, ‖Xκ t ω‖ ^ 2 ∂μ ≤ MX)
    (hX_mem : ∀ t ≤ T, MemLp (Xκ t) 2 μ)
    (hX_inc : ∀ s t, s ≤ t → t ≤ T → ∫ ω, ‖Xκ t ω - Xκ s ω‖ ^ 2 ∂μ ≤ Cinc * ((t : ℝ) - (s : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (p N : ℕ) (hp : 0 < p) (_hN : 0 < N) (pts : Fin p → U)
      (w : Fin p → Fin N → Ω → ℝ)
      (_hpts : ∀ i, pts i ∈ U_set)
      (_hw_meas : ∀ i k, Measurable[ℱ (k.val * (T / N))] (w i k))
      (_hw_nn : ∀ i k ω, 0 ≤ w i k ω)
      (_hw_sum : ∀ k ω, ∑ i : Fin p, w i k ω = 1),
      ∀ t ≤ T,
        ∫ ω, ‖∫ s in Ioc (0 : ℝ≥0) t,
          (F s (Xκ s ω) (cyclingControl T hp pts w s ω) -
            ∫ a, F s (Xκ s ω) a ∂(κ.kernel (s, ω))) ∂timeMeasure‖ ^ 2 ∂μ < ε := by
  by_cases hT0 : T = 0
  · subst hT0
    obtain ⟨a₀, ha₀⟩ := hUne
    refine ⟨1, 1, Nat.one_pos, Nat.one_pos, fun _ ↦ a₀, fun _ _ _ ↦ 1,
      fun _ ↦ ha₀, fun _ _ ↦ measurable_const, fun _ _ _ ↦ zero_le_one, fun _ _ ↦ by simp,
      fun t ht ↦ ?_⟩
    have ht0 : t = 0 := le_antisymm ht zero_le
    subst ht0
    simpa [Set.Ioc_self] using hε
  · have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
    -- Linear growth bound `‖F t x a‖ ≤ MF + LF * ‖x‖`
    have hF_grow (t : ℝ≥0) (ht : t ≤ T) (x : MultiState d) {a : U} (ha : a ∈ U_set) :
        ‖F t x a‖ ≤ MF + (LF : ℝ) * ‖x‖ := by
      have h1 := (hF_lip t a).dist_le_mul x 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at h1
      have h2 := norm_add_le (F t x a - F t 0 a) (F t 0 a)
      rw [sub_add_cancel] at h2
      linarith [hF_bd t ht a ha]
    -- Product L² integrability of `Xκ` on `trimMeasureT T ℱ`
    have hX_sq_int_prod : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Xκ z.1 z.2‖ ^ 2)
        ((timeMeasureT T).prod μ) := by
      have h_int_t : Integrable (fun s : ℝ≥0 ↦ ∫ ω, ‖Xκ s ω‖ ^ 2 ∂μ) (timeMeasureT T) := by
        have h_est := (integrable_const MX : Integrable (fun _ : ℝ≥0 ↦ MX) (timeMeasureT T))
        refine h_est.mono' ?_ ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact hX_mom s hs.2)
        have hsm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ ‖Xκ z.1 z.2‖ ^ 2) :=
          (continuous_norm.pow 2).comp_stronglyMeasurable
            (hX_pred.mono ℱ.predictable_le_prod)
        exact hsm.integral_prod_right.aestronglyMeasurable
      have hsm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ ‖Xκ z.1 z.2‖ ^ 2) :=
        (continuous_norm.pow 2).comp_stronglyMeasurable (hX_pred.mono ℱ.predictable_le_prod)
      exact (integrable_prod_iff hsm.aestronglyMeasurable).mpr
        ⟨(ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ (hX_mem s hs.2).norm.integrable_sq,
         h_int_t.congr (ae_of_all _ fun s ↦ integral_congr_ae (ae_of_all _ fun ω ↦
           (Real.norm_of_nonneg (sq_nonneg _)).symm))⟩
    -- Choose truncation radius `R` so tail of `8 * (MF² + LF² * ‖Xκ‖²)` on `{R < ‖Xκ‖}` is tiny
    let g_tail : ℝ≥0 × Ω → ℝ := fun z ↦ 8 * (MF ^ 2 + (LF : ℝ) ^ 2 * ‖Xκ z.1 z.2‖ ^ 2)
    have hg_tail_nn (z : ℝ≥0 × Ω) : 0 ≤ g_tail z := by positivity
    have hg_tail_int : Integrable g_tail ((timeMeasureT T).prod μ) :=
      ((integrable_const (MF ^ 2)).add (hX_sq_int_prod.const_mul ((LF : ℝ) ^ 2))).const_mul 8
    have hδ_tail : 0 < ε / (1000 * (T : ℝ)) := by positivity
    obtain ⟨R, hR_nn, hR_tail⟩ := exists_tail_trunc_radius hg_tail_nn hg_tail_int
      (continuous_norm.comp_stronglyMeasurable
        (hX_pred.mono ℱ.predictable_le_prod)).aestronglyMeasurable hδ_tail
    -- Heine–Cantor uniform continuity of `F` on `[0, T] × closedBall 0 R × U_set`
    let K_box : Set ((ℝ≥0 × MultiState d) × U) :=
      (Icc 0 T ×ˢ Metric.closedBall (0 : MultiState d) R) ×ˢ U_set
    have hK_comp : IsCompact K_box :=
      (isCompact_Icc.prod (isCompact_closedBall (0 : MultiState d) R)).prod hUc
    have huc := hK_comp.uniformContinuousOn_of_continuous hF_cont.continuousOn
    let ε_u : ℝ := Real.sqrt (ε / (1000 * (T : ℝ) ^ 2))
    have hε_u_pos : 0 < ε_u := Real.sqrt_pos.mpr (by positivity)
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη_pos, hη⟩ := huc ε_u hε_u_pos
    -- Finite disjoint Borel partition of `U_set` with radius `< η`
    obtain ⟨p, hp, pts, cells, hpts_mem, hcells_meas, hcells_sub, hcells_dist,
      hcells_disj, hcells_union⟩ := exists_finite_borel_partition hUc hUne hη_pos
    let w_raw : Fin p → ℝ≥0 → Ω → ℝ := fun i ↦ relaxedCellWeight κ cells i
    have hw_raw_pred (i : Fin p) : IsStronglyPredictable ℱ (w_raw i) :=
      relaxedCellWeight_isStronglyPredictable κ hcells_meas i
    have hw_raw_bds (i : Fin p) (t : ℝ≥0) (ω : Ω) : 0 ≤ w_raw i t ω ∧ w_raw i t ω ≤ 1 :=
      relaxedCellWeight_bounds κ cells i t ω
    have hw_raw_sum (t : ℝ≥0) (ω : Ω) : ∑ i : Fin p, w_raw i t ω = 1 :=
      relaxedCellWeight_sum_eq_one κ hcells_meas hcells_disj hcells_union t ω
    -- Choose `N` large enough for: (a) `L²` averaging of all `w_raw i`, (b) time continuity `< η`,
    -- (c) state increment `Cinc * Δ` small, (d) partial-cell boundary `Δ²` small
    let M_R : ℝ := MF + (LF : ℝ) * R
    have hM_R_nn : 0 ≤ M_R := by positivity
    let δ_w : ℝ := ε / (1000 * (T : ℝ) * (p : ℝ) ^ 2 * (max M_R 1) ^ 2)
    have hδ_w_pos : 0 < δ_w := by positivity
    have h_N_each (i : Fin p) : ∃ Ni : ℕ, 0 < Ni ∧ ∀ N ≥ Ni,
        ∫ z, (w_raw i z.1 z.2 - shiftedCellAvg T N (w_raw i) 0 z.1 z.2) ^ 2
          ∂(trimMeasureT (μ := μ) T ℱ) < δ_w :=
      shiftedCellAvg_l2_tendsto T (hw_raw_pred i)
        (MemLp.of_bound (hw_raw_pred i).aestronglyMeasurable 1
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, Function.uncurry_apply_pair,
              abs_of_nonneg (hw_raw_bds i z.1 z.2).1]
            exact (hw_raw_bds i z.1 z.2).2))
        hδ_w_pos
    choose N_w hNw_pos hNw using h_N_each
    -- Single `N` satisfying all four conditions simultaneously
    let N_avg : ℕ := Finset.univ.sup N_w
    let bound_time : ℝ := (T : ℝ) / η + 1
    let bound_inc : ℝ := 1000 * (T : ℝ) ^ 3 * (LF : ℝ) ^ 2 * Cinc / ε + 1
    let bound_part : ℝ := 1000 * (MF ^ 2 + (LF : ℝ) ^ 2 * MX) * (T : ℝ) ^ 2 / ε + 1
    let bound_w0 : ℝ := 1000 * (T : ℝ) ^ 2 * (p : ℝ) ^ 2 * (max M_R 1) ^ 2 / ε + 1
    obtain ⟨N_big, hN_big⟩ := exists_nat_gt
      (max (max bound_time bound_inc) (max bound_part bound_w0))
    let N : ℕ := max (max N_avg 1) N_big
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos ((le_max_right _ _).trans (le_max_left _ _))
    let c₀ : Fin p → ℝ := fun i ↦ if i.val = 0 then 1 else 0
    have hc0_bds (i : Fin p) : 0 ≤ c₀ i ∧ c₀ i ≤ 1 := by
      dsimp only [c₀]; split_ifs <;> norm_num
    have hc0_sum : ∑ i : Fin p, c₀ i = 1 := by
      have : (⟨0, hp⟩ : Fin p) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨0, hp⟩]
      · simp [c₀]
      · intro i _ hi; have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [c₀, this]
      · intro h; exact absurd this h
    let w : Fin p → Fin N → Ω → ℝ := fun i k ω ↦ shiftedCellAvgVal T N (w_raw i) (c₀ i) k ω
    have hw_meas (i : Fin p) (k : Fin N) : Measurable[ℱ (k.val * (T / N))] (w i k) :=
      measurable_shiftedCellAvgVal T N (hw_raw_pred i) (c₀ i) k
    have hw_nn (i : Fin p) (k : Fin N) (ω : Ω) : 0 ≤ w i k ω :=
      (shiftedCellAvgVal_bounds T hN_pos (hw_raw_pred i)
        (fun s ω' ↦ (hw_raw_bds i s ω').1) (fun s ω' ↦ (hw_raw_bds i s ω').2)
        (hc0_bds i).1 (hc0_bds i).2 k ω).1
    have hw_le (i : Fin p) (k : Fin N) (ω : Ω) : w i k ω ≤ 1 :=
      (shiftedCellAvgVal_bounds T hN_pos (hw_raw_pred i)
        (fun s ω' ↦ (hw_raw_bds i s ω').1) (fun s ω' ↦ (hw_raw_bds i s ω').2)
        (hc0_bds i).1 (hc0_bds i).2 k ω).2
    have hw_sum (k : Fin N) (ω : Ω) : ∑ i : Fin p, w i k ω = 1 :=
      shiftedCellAvgVal_sum_eq_one T hT0 hN_pos hw_raw_pred
        (fun i s ω' ↦ (hw_raw_bds i s ω').1) (fun i s ω' ↦ (hw_raw_bds i s ω').2)
        hw_raw_sum hc0_sum k ω
    refine ⟨p, N, hp, hN_pos, pts, w, hpts_mem, hw_meas, hw_nn, hw_sum, fun t ht ↦ ?_⟩
    let Δ : ℝ≥0 := T / N
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
      exact_mod_cast div_pos (pos_iff_ne_zero.mpr hT0) (Nat.cast_pos.mpr hN_pos)
    have hNΔ : (N : ℝ≥0) * Δ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN_pos.ne')
    have hΔ_le_T : (Δ : ℝ) ≤ (T : ℝ) := by
      change (T : ℝ) / (N : ℝ) ≤ (T : ℝ)
      exact div_le_self hT_pos.le (by exact_mod_cast hN_pos)
    have hN_ge_big : ∀ b ≤ max (max bound_time bound_inc) (max bound_part bound_w0),
        b < (N : ℝ) := fun b hb ↦
      hb.trans_lt (hN_big.trans_le (by exact_mod_cast le_max_right _ _))
    have hΔ_lt_η : (Δ : ℝ) < η := by
      have h1 := hN_ge_big bound_time ((le_max_left _ _).trans (le_max_left _ _))
      have : (T : ℝ) / η < (N : ℝ) := by dsimp [bound_time] at h1; linarith
      have : (T : ℝ) < (N : ℝ) * η := (div_lt_iff₀ hη_pos).mp this
      change (T : ℝ) / (N : ℝ) < η
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]; linarith
    have h_inc_small : (T : ℝ) ^ 2 * (LF : ℝ) ^ 2 * Cinc * (Δ : ℝ) < ε / 1000 := by
      have h1 := hN_ge_big bound_inc ((le_max_right _ _).trans (le_max_left _ _))
      have h2 : 1000 * (T : ℝ) ^ 3 * (LF : ℝ) ^ 2 * Cinc / ε < (N : ℝ) := by
        dsimp [bound_inc] at h1; linarith
      have h3 := (div_lt_iff₀ hε).mp h2
      have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      change (T : ℝ) ^ 2 * (LF : ℝ) ^ 2 * Cinc * ((T : ℝ) / (N : ℝ)) < ε / 1000
      rw [show (T : ℝ) ^ 2 * (LF : ℝ) ^ 2 * Cinc * ((T : ℝ) / (N : ℝ)) =
          ((T : ℝ) ^ 3 * (LF : ℝ) ^ 2 * Cinc) / (N : ℝ) by ring, div_lt_iff₀ hN_r]
      linarith
    have h_part_small : (MF ^ 2 + (LF : ℝ) ^ 2 * MX) * (T : ℝ) * (Δ : ℝ) < ε / 1000 := by
      have h1 := hN_ge_big bound_part ((le_max_left _ _).trans (le_max_right _ _))
      have h2 : 1000 * (MF ^ 2 + (LF : ℝ) ^ 2 * MX) * (T : ℝ) ^ 2 / ε < (N : ℝ) := by
        dsimp [bound_part] at h1; linarith
      have h3 := (div_lt_iff₀ hε).mp h2
      change (MF ^ 2 + (LF : ℝ) ^ 2 * MX) * (T : ℝ) * ((T : ℝ) / (N : ℝ)) < ε / 1000
      have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      rw [show (MF ^ 2 + (LF : ℝ) ^ 2 * MX) * (T : ℝ) * ((T : ℝ) / (N : ℝ)) =
          ((MF ^ 2 + (LF : ℝ) ^ 2 * MX) * (T : ℝ) ^ 2) / (N : ℝ) by ring, div_lt_iff₀ hN_r]
      linarith
    have h_w0_small : (T : ℝ) * (p : ℝ) ^ 2 * (max M_R 1) ^ 2 * (Δ : ℝ) < ε / 1000 := by
      have h1 := hN_ge_big bound_w0 ((le_max_right _ _).trans (le_max_right _ _))
      have h2 : 1000 * (T : ℝ) ^ 2 * (p : ℝ) ^ 2 * (max M_R 1) ^ 2 / ε < (N : ℝ) := by
        dsimp [bound_w0] at h1; linarith
      have h3 := (div_lt_iff₀ hε).mp h2
      change (T : ℝ) * (p : ℝ) ^ 2 * (max M_R 1) ^ 2 * ((T : ℝ) / (N : ℝ)) < ε / 1000
      have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      rw [show (T : ℝ) * (p : ℝ) ^ 2 * (max M_R 1) ^ 2 * ((T : ℝ) / (N : ℝ)) =
          ((T : ℝ) ^ 2 * (p : ℝ) ^ 2 * (max M_R 1) ^ 2) / (N : ℝ) by ring, div_lt_iff₀ hN_r]
      linarith
    -- Shared measurability & growth helpers
    let w_avg : Fin p → ℝ≥0 → Ω → ℝ := fun i ↦ shiftedCellAvg T N (w_raw i) (c₀ i)
    have hw_avg_pred (i : Fin p) : IsStronglyPredictable ℱ (w_avg i) :=
      isStronglyPredictable_shiftedCellAvg T N (hw_raw_pred i) (c₀ i)
    have hcell_disj_t {k₁ k₂ : Fin N} (hk : k₁ ≠ k₂) {s : ℝ≥0}
        (h1 : s ∈ Ioc (k₁.val * Δ) ((k₁.val + 1 : ℕ) * Δ))
        (h2 : s ∈ Ioc (k₂.val * Δ) ((k₂.val + 1 : ℕ) * Δ)) : False := by
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · exact not_lt.mpr (h1.2.trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) bot_le)) h2.1
      · exact not_lt.mpr (h2.2.trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) bot_le)) h1.1
    have hcell_mem_of_Ioc {s : ℝ≥0} (hs : s ∈ Ioc (0 : ℝ≥0) T) :
        ∃ k : Fin N, s ∈ Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ) := by
      obtain ⟨k, _, hk⟩ := exists_mem_cyclingCell T hp hN_pos hw_nn hw_sum hs (Classical.choice
        (show Nonempty Ω from by
          by_contra hempty; rw [not_nonempty_iff] at hempty
          exact absurd (IsProbabilityMeasure.measure_univ (μ := μ))
            (by simp [Set.eq_empty_of_isEmpty])))
      exact ⟨k, cyclingCell_subset_gridCell T hw_nn hw_sum k _ hk⟩
    have hw_avg_eq_w (k : Fin N) {s : ℝ≥0}
        (hs : s ∈ Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)) (i : Fin p) (ω : Ω) :
        w_avg i s ω = w i k ω := by
      dsimp only [w_avg, shiftedCellAvg, w]
      · rw [Finset.sum_eq_single k]
        · rw [Set.indicator_of_mem hs]
        · intro k' _ hk'; exact Set.indicator_of_notMem (fun h ↦ hcell_disj_t hk' h hs) _
        · intro h; exact absurd (Finset.mem_univ k) h
    have hw_avg_bds {s : ℝ≥0} (hs : s ∈ Ioc (0 : ℝ≥0) T) (i : Fin p) (ω : Ω) :
        0 ≤ w_avg i s ω ∧ w_avg i s ω ≤ 1 := by
      obtain ⟨k, hk⟩ := hcell_mem_of_Ioc hs
      rw [hw_avg_eq_w k hk i ω]; exact ⟨hw_nn i k ω, hw_le i k ω⟩
    have hw_avg_sum {s : ℝ≥0} (hs : s ∈ Ioc (0 : ℝ≥0) T) (ω : Ω) :
        ∑ i : Fin p, w_avg i s ω = 1 := by
      obtain ⟨k, hk⟩ := hcell_mem_of_Ioc hs
      simp_rw [hw_avg_eq_w k hk _ ω]; exact hw_sum k ω
    have hsm_t : StronglyMeasurable[ℱ.predictable] (fun z : ℝ≥0 × Ω ↦ z.1) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have h1 : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ).toNNReal) :=
        continuous_real_toNNReal.comp_stronglyMeasurable (continuous_fst_stronglyPredictable ℱ)
      have heq : (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ).toNNReal) = fun z ↦ z.1 :=
        funext fun z ↦ Real.toNNReal_coe
      exact heq ▸ h1
    let u_adm := cyclingAdmissibleControl T hp pts hpts_mem hw_meas hw_nn hw_sum
    let φ₁ : ℝ≥0 → Ω → E := fun s ω ↦ F s (Xκ s ω) (cyclingControl T hp pts w s ω)
    let φ₂ : ℝ≥0 → Ω → E := fun s ω ↦ ∑ i : Fin p, w_avg i s ω • F s (Xκ s ω) (pts i)
    let φ₃ : ℝ≥0 → Ω → E := fun s ω ↦ ∑ i : Fin p, w_raw i s ω • F s (Xκ s ω) (pts i)
    let φ₄ : ℝ≥0 → Ω → E := fun s ω ↦ ∫ a, F s (Xκ s ω) a ∂(κ.kernel (s, ω))
    have hφ1_pred : IsStronglyPredictable ℱ φ₁ := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact hF_cont.comp_stronglyMeasurable ((hsm_t.prodMk hX_pred).prodMk u_adm.predictable)
    have hφi_pred (i : Fin p) : IsStronglyPredictable ℱ (fun s ω ↦ F s (Xκ s ω) (pts i)) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact hF_cont.comp_stronglyMeasurable ((hsm_t.prodMk hX_pred).prodMk stronglyMeasurable_const)
    have hφ2_pred : IsStronglyPredictable ℱ φ₂ :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hw_avg_pred i).smul (hφi_pred i)
    have hφ3_pred : IsStronglyPredictable ℱ φ₃ :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hw_raw_pred i).smul (hφi_pred i)
    have hφ4_pred : IsStronglyPredictable ℱ φ₄ := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have harg : StronglyMeasurable (fun p : (ℝ≥0 × Ω) × U ↦ F p.1.1 (Xκ p.1.1 p.1.2) p.2) :=
        hF_cont.comp_stronglyMeasurable
          (((hsm_t.comp_measurable measurable_fst).prodMk
            (hX_pred.comp_measurable measurable_fst)).prodMk measurable_snd.stronglyMeasurable)
      exact harg.integral_kernel_prod_right'
    have h_lhs_m_14 (t' : ℝ≥0) : AEStronglyMeasurable (fun ω ↦
        ‖∫ s in Ioc (0 : ℝ≥0) t', (φ₁ s ω - φ₄ s ω) ∂timeMeasure‖ ^ 2) μ :=
      ((continuous_norm.pow 2).comp_stronglyMeasurable
        (((hφ1_pred.sub hφ4_pred).mono ℱ.predictable_le_prod).integral_prod_left))
        |>.aestronglyMeasurable
    have hφ_bd {s : ℝ≥0} (hs : s ∈ Ioc (0 : ℝ≥0) T) (ω : Ω) :
        ‖φ₁ s ω‖ ≤ MF + (LF : ℝ) * ‖Xκ s ω‖ ∧
        ‖φ₂ s ω‖ ≤ MF + (LF : ℝ) * ‖Xκ s ω‖ ∧
        ‖φ₃ s ω‖ ≤ MF + (LF : ℝ) * ‖Xκ s ω‖ ∧
        ‖φ₄ s ω‖ ≤ MF + (LF : ℝ) * ‖Xκ s ω‖ := by
      refine ⟨hF_grow s hs.2 _ (u_adm.mem_constraint s ω), ?_, ?_, ?_⟩
      · calc ‖φ₂ s ω‖ ≤ ∑ i : Fin p, ‖w_avg i s ω • F s (Xκ s ω) (pts i)‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin p, w_avg i s ω * (MF + (LF : ℝ) * ‖Xκ s ω‖) :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [norm_smul, Real.norm_of_nonneg (hw_avg_bds hs i ω).1]
                exact mul_le_mul_of_nonneg_left (hF_grow s hs.2 _ (hpts_mem i))
                  (hw_avg_bds hs i ω).1
          _ = MF + (LF : ℝ) * ‖Xκ s ω‖ := by rw [← Finset.sum_mul, hw_avg_sum hs ω, one_mul]
      · calc ‖φ₃ s ω‖ ≤ ∑ i : Fin p, ‖w_raw i s ω • F s (Xκ s ω) (pts i)‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin p, w_raw i s ω * (MF + (LF : ℝ) * ‖Xκ s ω‖) :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [norm_smul, Real.norm_of_nonneg (hw_raw_bds i s ω).1]
                exact mul_le_mul_of_nonneg_left (hF_grow s hs.2 _ (hpts_mem i))
                  (hw_raw_bds i s ω).1
          _ = MF + (LF : ℝ) * ‖Xκ s ω‖ := by rw [← Finset.sum_mul, hw_raw_sum s ω, one_mul]
      · calc ‖φ₄ s ω‖ ≤ ∫ a, ‖F s (Xκ s ω) a‖ ∂(κ.kernel (s, ω)) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _a, (MF + (LF : ℝ) * ‖Xκ s ω‖) ∂(κ.kernel (s, ω)) := by
              refine integral_mono_ae ?_ (integrable_const _)
                ((κ.supported_on s ω).mono fun a ha ↦ hF_grow s hs.2 _ ha)
              exact Integrable.of_bound
                ((hF_cont.comp ((continuous_const.prodMk continuous_const).prodMk
                  continuous_id)).norm.aestronglyMeasurable) (MF + (LF : ℝ) * ‖Xκ s ω‖)
                ((κ.supported_on s ω).mono fun a ha ↦ by
                  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hF_grow s hs.2 _ ha)
          _ = MF + (LF : ℝ) * ‖Xκ s ω‖ := by simp [probReal_univ]
    have hL2_of_bd {φ : ℝ≥0 → Ω → E} (hp_φ : IsStronglyPredictable ℱ φ)
        (hb_φ : ∀ s ∈ Ioc (0 : ℝ≥0) T, ∀ ω, ‖φ s ω‖ ≤ MF + (LF : ℝ) * ‖Xκ s ω‖) :
        Integrable (fun z : ℝ≥0 × Ω ↦ ‖φ z.1 z.2‖ ^ 2) ((timeMeasureT T).prod μ) := by
      refine (hg_tail_int).mono'
        ((continuous_norm.pow 2).comp_stronglyMeasurable
          (hp_φ.mono ℱ.predictable_le_prod)).aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
        with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := hb_φ z.1 hz z.2
      dsimp only [g_tail]
      nlinarith [sq_nonneg (MF - (LF : ℝ) * ‖Xκ z.1 z.2‖), norm_nonneg (φ z.1 z.2)]
    have hφ_sub_int {φ ψ : ℝ≥0 → Ω → E} (hp_φ : IsStronglyPredictable ℱ φ)
        (hp_ψ : IsStronglyPredictable ℱ ψ)
        (hb_φ : ∀ s ∈ Ioc (0 : ℝ≥0) T, ∀ ω, ‖φ s ω‖ ≤ MF + (LF : ℝ) * ‖Xκ s ω‖)
        (hb_ψ : ∀ s ∈ Ioc (0 : ℝ≥0) T, ∀ ω, ‖ψ s ω‖ ≤ MF + (LF : ℝ) * ‖Xκ s ω‖) :
        Integrable (fun z : ℝ≥0 × Ω ↦ ‖φ z.1 z.2 - ψ z.1 z.2‖ ^ 2) ((timeMeasureT T).prod μ) := by
      refine hg_tail_int.mono'
        ((continuous_norm.pow 2).comp_stronglyMeasurable
          ((hp_φ.sub hp_ψ).mono ℱ.predictable_le_prod)).aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
        with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖φ z.1 z.2 - ψ z.1 z.2‖ ≤ 2 * (MF + (LF : ℝ) * ‖Xκ z.1 z.2‖) :=
        (norm_sub_le _ _).trans (by linarith [hb_φ z.1 hz z.2, hb_ψ z.1 hz z.2])
      dsimp only [g_tail]
      nlinarith [sq_nonneg (MF - (LF : ℝ) * ‖Xκ z.1 z.2‖), norm_nonneg (φ z.1 z.2 - ψ z.1 z.2)]
    -- Helper: Cauchy–Schwarz in time on `(0, t]`, `𝔼‖∫_{(0, t]} f(s) ds‖² ≤ T ∫_{(0, T] × Ω} ‖f‖²`
    have hCS_int {f : ℝ≥0 → Ω → E} (hf_p : IsStronglyPredictable ℱ f)
        (hf_sq : Integrable (fun z : ℝ≥0 × Ω ↦ ‖f z.1 z.2‖ ^ 2) ((timeMeasureT T).prod μ))
        {g : ℝ≥0 × Ω → ℝ} (hg_i : Integrable g ((timeMeasureT T).prod μ))
        (hfg : ∀ᵐ z ∂((timeMeasureT T).prod μ), ‖f z.1 z.2‖ ^ 2 ≤ g z) :
        Integrable (fun ω ↦ ‖∫ s in Ioc (0 : ℝ≥0) t, f s ω ∂timeMeasure‖ ^ 2) μ ∧
        ∫ ω, ‖∫ s in Ioc (0 : ℝ≥0) t, f s ω ∂timeMeasure‖ ^ 2 ∂μ ≤
          (T : ℝ) * ∫ z, g z ∂((timeMeasureT T).prod μ) := by
      have hf_sm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ f z.1 z.2) :=
        hf_p.mono ℱ.predictable_le_prod
      have h_int_m : StronglyMeasurable
          (fun ω ↦ ‖∫ s in Ioc (0 : ℝ≥0) t, f s ω ∂timeMeasure‖ ^ 2) :=
        (continuous_norm.pow 2).comp_stronglyMeasurable (hf_sm.integral_prod_left)
      have h_pt_cs : ∀ᵐ ω ∂μ,
          ‖∫ s in Ioc (0 : ℝ≥0) t, f s ω ∂timeMeasure‖ ^ 2 ≤
            (T : ℝ) * ∫ s in Ioc (0 : ℝ≥0) T, ‖f s ω‖ ^ 2 ∂timeMeasure := by
        filter_upwards [hf_sq.prod_left_ae] with ω hω_sq
        have hm_s : AEStronglyMeasurable (fun s ↦ ‖f s ω‖) (timeMeasureT T) :=
          (hf_sm.comp_measurable (measurable_prodMk_right (y := ω))).norm.aestronglyMeasurable
        have hlp_T : MemLp (fun s ↦ ‖f s ω‖) 2 (timeMeasureT T) :=
          (memLp_two_iff_integrable_sq hm_s).mpr
            (hω_sq.congr (ae_of_all _ fun s ↦ by simp))
        have hlp_t : MemLp (fun s ↦ ‖f s ω‖) 2 (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) :=
          hlp_T.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl)
        have : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) :=
          ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
        have hcs := MathFin.sq_integral_le_measureReal_mul hlp_t
        have hvol_t : (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)).real Set.univ = (t : ℝ) := by
          simp [Measure.real, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        rw [← Measure.real, hvol_t] at hcs
        calc ‖∫ s in Ioc (0 : ℝ≥0) t, f s ω ∂timeMeasure‖ ^ 2
            ≤ (∫ s in Ioc (0 : ℝ≥0) t, ‖f s ω‖ ∂timeMeasure) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
          _ ≤ (t : ℝ) * ∫ s in Ioc (0 : ℝ≥0) t, ‖f s ω‖ ^ 2 ∂timeMeasure := hcs
          _ ≤ (T : ℝ) * ∫ s in Ioc (0 : ℝ≥0) T, ‖f s ω‖ ^ 2 ∂timeMeasure :=
              mul_le_mul (by exact_mod_cast ht)
                (setIntegral_mono_set hω_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
                  (Eventually.of_forall (Ioc_subset_Ioc_right ht)))
                (integral_nonneg fun _ ↦ sq_nonneg _) hT_pos.le
      have h_rhs_int : Integrable
          (fun ω ↦ (T : ℝ) * ∫ s in Ioc (0 : ℝ≥0) T, ‖f s ω‖ ^ 2 ∂timeMeasure) μ :=
        hf_sq.integral_prod_right.const_mul (T : ℝ)
      have h_lhs_int : Integrable
          (fun ω ↦ ‖∫ s in Ioc (0 : ℝ≥0) t, f s ω ∂timeMeasure‖ ^ 2) μ :=
        h_rhs_int.mono' h_int_m.aestronglyMeasurable
          (h_pt_cs.mono fun ω hω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
      refine ⟨h_lhs_int, ?_⟩
      calc ∫ ω, ‖∫ s in Ioc (0 : ℝ≥0) t, f s ω ∂timeMeasure‖ ^ 2 ∂μ
          ≤ ∫ ω, (T : ℝ) * ∫ s in Ioc (0 : ℝ≥0) T, ‖f s ω‖ ^ 2 ∂timeMeasure ∂μ :=
            integral_mono_ae h_lhs_int h_rhs_int h_pt_cs
        _ = (T : ℝ) * ∫ ω, ∫ s in Ioc (0 : ℝ≥0) T, ‖f s ω‖ ^ 2 ∂timeMeasure ∂μ :=
            integral_const_mul _ _
        _ = (T : ℝ) * ∫ z, ‖f z.1 z.2‖ ^ 2 ∂((timeMeasureT T).prod μ) := by
            rw [MeasureTheory.integral_prod_symm (fun z : ℝ≥0 × Ω ↦ ‖f z.1 z.2‖ ^ 2) hf_sq]
            rfl
        _ ≤ (T : ℝ) * ∫ z, g z ∂((timeMeasureT T).prod μ) :=
            mul_le_mul_of_nonneg_left (integral_mono_ae hf_sq hg_i hfg) hT_pos.le
    -- Helper: integrable `f` on `Ioc 0 t` for `μ`-a.e. `ω`
    have h_ae_int {f : ℝ≥0 → Ω → E} (hf_p : IsStronglyPredictable ℱ f)
        (hb_f : ∀ s ∈ Ioc (0 : ℝ≥0) T, ∀ ω, ‖f s ω‖ ≤ 2 * (MF + (LF : ℝ) * ‖Xκ s ω‖)) :
        ∀ᵐ ω ∂μ, IntegrableOn (fun s ↦ f s ω) (Ioc (0 : ℝ≥0) T) timeMeasure := by
      have hf_sm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ f z.1 z.2) :=
        hf_p.mono ℱ.predictable_le_prod
      have hf_sq : Integrable (fun z : ℝ≥0 × Ω ↦ ‖f z.1 z.2‖ ^ 2) ((timeMeasureT T).prod μ) := by
        refine hg_tail_int.mono'
          ((continuous_norm.pow 2).comp_stronglyMeasurable hf_sm).aestronglyMeasurable ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
          with z hz
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := hb_f z.1 hz z.2
        dsimp only [g_tail]
        nlinarith [sq_nonneg (MF - (LF : ℝ) * ‖Xκ z.1 z.2‖), norm_nonneg (f z.1 z.2)]
      filter_upwards [hf_sq.prod_left_ae] with ω hω_sq
      have hm_s : AEStronglyMeasurable (fun s ↦ f s ω) (timeMeasureT T) :=
        (hf_sm.comp_measurable (measurable_prodMk_right (y := ω))).aestronglyMeasurable
      exact ((memLp_two_iff_integrable_sq hm_s.norm).mpr
        (hω_sq.congr (ae_of_all _ fun s ↦ by simp))).integrable one_le_two |>.mono' hm_s
        (ae_of_all _ fun _ ↦ le_rfl)
    have h_bd_12 : ∀ s ∈ Ioc (0 : ℝ≥0) T, ∀ ω,
        ‖φ₁ s ω - φ₂ s ω‖ ≤ 2 * (MF + (LF : ℝ) * ‖Xκ s ω‖) := fun s hs ω ↦
      (norm_sub_le _ _).trans (by linarith [(hφ_bd hs ω).1, (hφ_bd hs ω).2.1])
    have h_bd_23 : ∀ s ∈ Ioc (0 : ℝ≥0) T, ∀ ω,
        ‖φ₂ s ω - φ₃ s ω‖ ≤ 2 * (MF + (LF : ℝ) * ‖Xκ s ω‖) := fun s hs ω ↦
      (norm_sub_le _ _).trans (by linarith [(hφ_bd hs ω).2.1, (hφ_bd hs ω).2.2.1])
    have h_bd_34 : ∀ s ∈ Ioc (0 : ℝ≥0) T, ∀ ω,
        ‖φ₃ s ω - φ₄ s ω‖ ≤ 2 * (MF + (LF : ℝ) * ‖Xκ s ω‖) := fun s hs ω ↦
      (norm_sub_le _ _).trans (by linarith [(hφ_bd hs ω).2.2.1, (hφ_bd hs ω).2.2.2])
    let tail_ind : ℝ≥0 × Ω → ℝ := fun z ↦ ({z | R < ‖Xκ z.1 z.2‖}).indicator g_tail z
    have htail_m : MeasurableSet {z : ℝ≥0 × Ω | R < ‖Xκ z.1 z.2‖} :=
      measurableSet_lt measurable_const
        (continuous_norm.comp_stronglyMeasurable (hX_pred.mono ℱ.predictable_le_prod)).measurable
    have htail_int : Integrable tail_ind ((timeMeasureT T).prod μ) :=
      hg_tail_int.indicator htail_m
    have htail_lt : ∫ z, tail_ind z ∂((timeMeasureT T).prod μ) < ε / (1000 * (T : ℝ)) := by
      rwa [integral_indicator htail_m]
    -- **Term C (quantization):** `∫ ω, ‖∫ (φ₃ - φ₄)‖² < 2 * ε / 1000`
    have hC : Integrable (fun ω ↦ ‖∫ s in Ioc (0 : ℝ≥0) t, (φ₃ s ω - φ₄ s ω) ∂timeMeasure‖ ^ 2) μ
        ∧ ∫ ω, ‖∫ s in Ioc (0 : ℝ≥0) t, (φ₃ s ω - φ₄ s ω) ∂timeMeasure‖ ^ 2 ∂μ <
          2 * (ε / 1000) := by
      have hg_C : Integrable (fun z : ℝ≥0 × Ω ↦ ε_u ^ 2 + tail_ind z) ((timeMeasureT T).prod μ) :=
        (integrable_const _).add htail_int
      have h_pw : ∀ᵐ z ∂((timeMeasureT T).prod μ),
          ‖φ₃ z.1 z.2 - φ₄ z.1 z.2‖ ^ 2 ≤ ε_u ^ 2 + tail_ind z := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
          with z hz
        by_cases hR : ‖Xκ z.1 z.2‖ ≤ R
        · have h_diff : ‖φ₃ z.1 z.2 - φ₄ z.1 z.2‖ ≤ ε_u := by
            have h_int_a : Integrable (fun a ↦ F z.1 (Xκ z.1 z.2) a) (κ.kernel z) :=
              Integrable.of_bound
                ((hF_cont.comp ((continuous_const.prodMk continuous_const).prodMk
                  continuous_id)).aestronglyMeasurable) (MF + (LF : ℝ) * ‖Xκ z.1 z.2‖)
                ((κ.supported_on z.1 z.2).mono fun a ha ↦ hF_grow z.1 hz.2 _ ha)
            have h_phi4_sum : φ₄ z.1 z.2 =
                ∑ i : Fin p, ∫ a in cells i, F z.1 (Xκ z.1 z.2) a ∂(κ.kernel z) := by
              dsimp only [φ₄]
              have hcomp : κ.kernel z (⋃ i, cells i)ᶜ = 0 := by
                rw [hcells_union]; exact ae_iff.mp (κ.supported_on z.1 z.2)
              calc ∫ a, F z.1 (Xκ z.1 z.2) a ∂(κ.kernel z)
                  = ∫ a in ⋃ i, cells i, F z.1 (Xκ z.1 z.2) a ∂(κ.kernel z) := by
                    rw [← setIntegral_univ, ← Set.union_compl_self (⋃ i, cells i),
                      setIntegral_union disjoint_compl_right
                        (MeasurableSet.iUnion hcells_meas).compl
                        h_int_a.integrableOn h_int_a.integrableOn,
                      MeasureTheory.setIntegral_measure_zero _ hcomp, add_zero]
                _ = ∑ i : Fin p, ∫ a in cells i, F z.1 (Xκ z.1 z.2) a ∂(κ.kernel z) := by
                    rw [integral_iUnion hcells_meas hcells_disj h_int_a.integrableOn, tsum_fintype]
            have h_phi3_sum : φ₃ z.1 z.2 =
                ∑ i : Fin p, ∫ _a in cells i, F z.1 (Xκ z.1 z.2) (pts i) ∂(κ.kernel z) := by
              dsimp only [φ₃, w_raw, relaxedCellWeight]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [setIntegral_const, Measure.real]
            rw [h_phi3_sum, h_phi4_sum, ← Finset.sum_sub_distrib]
            calc ‖∑ i : Fin p, (∫ _a in cells i, F z.1 (Xκ z.1 z.2) (pts i) ∂(κ.kernel z) -
                    ∫ a in cells i, F z.1 (Xκ z.1 z.2) a ∂(κ.kernel z))‖
                ≤ ∑ i : Fin p, ‖∫ a in cells i,
                    (F z.1 (Xκ z.1 z.2) (pts i) - F z.1 (Xκ z.1 z.2) a) ∂(κ.kernel z)‖ := by
                  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
                  have hci : IntegrableOn (fun _ : U ↦ F z.1 (Xκ z.1 z.2) (pts i))
                      (cells i) (κ.kernel z) := integrableOn_const (measure_ne_top _ _)
                  rw [integral_sub hci h_int_a.integrableOn]
              _ ≤ ∑ i : Fin p, ∫ _a in cells i, ε_u ∂(κ.kernel z) := by
                  refine Finset.sum_le_sum fun i _ ↦
                    (norm_integral_le_integral_norm _).trans ?_
                  have hci : IntegrableOn (fun _ : U ↦ F z.1 (Xκ z.1 z.2) (pts i))
                      (cells i) (κ.kernel z) := integrableOn_const (measure_ne_top _ _)
                  have hce : IntegrableOn (fun _ : U ↦ ε_u) (cells i) (κ.kernel z) :=
                    integrableOn_const (measure_ne_top _ _)
                  refine setIntegral_mono_on (hci.sub h_int_a.integrableOn).norm hce
                    (hcells_meas i) fun a ha ↦ ?_
                  have hd : dist ((z.1, Xκ z.1 z.2), pts i) ((z.1, Xκ z.1 z.2), a) < η := by
                    simpa [Prod.dist_eq, dist_comm] using hcells_dist i a ha
                  have hm1 : ((z.1, Xκ z.1 z.2), pts i) ∈ K_box :=
                    ⟨⟨⟨bot_le, hz.2⟩, by simpa [Metric.mem_closedBall] using hR⟩, hpts_mem i⟩
                  have hm2 : ((z.1, Xκ z.1 z.2), a) ∈ K_box :=
                    ⟨⟨⟨bot_le, hz.2⟩, by simpa [Metric.mem_closedBall] using hR⟩, hcells_sub i ha⟩
                  exact (by simpa [dist_eq_norm] using hη _ hm1 _ hm2 hd : _ < ε_u).le
              _ = ∑ i : Fin p, w_raw i z.1 z.2 * ε_u := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [setIntegral_const, smul_eq_mul, Measure.real]; rfl
              _ = ε_u := by rw [← Finset.sum_mul, hw_raw_sum z.1 z.2, one_mul]
          calc ‖φ₃ z.1 z.2 - φ₄ z.1 z.2‖ ^ 2 ≤ ε_u ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h_diff 2
            _ ≤ ε_u ^ 2 + tail_ind z := le_add_of_nonneg_right
                (Set.indicator_nonneg (fun _ _ ↦ hg_tail_nn _) z)
        · have h_big : R < ‖Xκ z.1 z.2‖ := not_le.mp hR
          have h1 := h_bd_34 z.1 hz z.2
          have h2 : ‖φ₃ z.1 z.2 - φ₄ z.1 z.2‖ ^ 2 ≤ g_tail z := by
            dsimp only [g_tail]
            nlinarith [sq_nonneg (MF - (LF : ℝ) * ‖Xκ z.1 z.2‖),
              norm_nonneg (φ₃ z.1 z.2 - φ₄ z.1 z.2)]
          rw [show tail_ind z = g_tail z from
            Set.indicator_of_mem (show z ∈ {z | R < ‖Xκ z.1 z.2‖} from h_big) _]
          linarith [sq_nonneg ε_u]
      obtain ⟨h_int, h_le⟩ := hCS_int (hφ3_pred.sub hφ4_pred)
        (hφ_sub_int hφ3_pred hφ4_pred (fun s hs ω ↦ (hφ_bd hs ω).2.2.1)
          (fun s hs ω ↦ (hφ_bd hs ω).2.2.2)) hg_C h_pw
      refine ⟨h_int, h_le.trans_lt ?_⟩
      rw [integral_add (integrable_const _) htail_int]
      have hvol_prod : ((timeMeasureT T).prod μ).real Set.univ = (T : ℝ) := by
        rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
          show timeMeasureT T Set.univ = ENNReal.ofReal (T : ℝ) by
            simp [timeMeasureT, MathFin.ItoIntegralL2.timeMeasure_Ioc],
          measure_univ, mul_one, ENNReal.toReal_ofReal hT_pos.le]
      have h_e1 : (T : ℝ) * (∫ _z, ε_u ^ 2 ∂((timeMeasureT T).prod μ)) = ε / 1000 := by
        rw [integral_const, smul_eq_mul, hvol_prod, Real.sq_sqrt (by positivity)]
        field_simp [hT_pos.ne']
      have h_e2 : (T : ℝ) * (∫ z, tail_ind z ∂((timeMeasureT T).prod μ)) < ε / 1000 := by
        have := mul_lt_mul_of_pos_left htail_lt hT_pos
        field_simp [hT_pos.ne'] at this ⊢; linarith
      rw [show ∫ _z, ε_u ^ 2 ∂((timeMeasureT T).prod μ) =
        (T : ℝ) * ε_u ^ 2 by rw [integral_const, smul_eq_mul, hvol_prod]]
      rw [Real.sq_sqrt (by positivity)]
      have h_e1' : (T : ℝ) * ((T : ℝ) * (ε / (1000 * (T : ℝ) ^ 2))) = ε / 1000 := by
        field_simp [hT_pos.ne']
      linarith
    -- **Term B (weight shift averaging):** `∫ ω, ‖∫ (φ₂ - φ₃)‖² < 3 * ε / 1000`
    have hB : Integrable (fun ω ↦ ‖∫ s in Ioc (0 : ℝ≥0) t, (φ₂ s ω - φ₃ s ω) ∂timeMeasure‖ ^ 2) μ
        ∧ ∫ ω, ‖∫ s in Ioc (0 : ℝ≥0) t, (φ₂ s ω - φ₃ s ω) ∂timeMeasure‖ ^ 2 ∂μ <
          3 * (ε / 1000) := by
      let w_err : ℝ≥0 × Ω → ℝ := fun z ↦
        (p : ℝ) * (max M_R 1) ^ 2 * ∑ i : Fin p, (w_avg i z.1 z.2 - w_raw i z.1 z.2) ^ 2
      have hw_diff_int (i : Fin p) :
          Integrable (fun z : ℝ≥0 × Ω ↦ (w_avg i z.1 z.2 - w_raw i z.1 z.2) ^ 2)
            ((timeMeasureT T).prod μ) :=
        Integrable.of_bound
          ((((hw_avg_pred i).sub (hw_raw_pred i)).pow 2).mono
            ℱ.predictable_le_prod).aestronglyMeasurable 1
          ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono
            fun z hz ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact sq_sub_le_one_of_Icc (hw_avg_bds hz i z.2) (hw_raw_bds i z.1 z.2))
      have hw_err_int : Integrable w_err ((timeMeasureT T).prod μ) :=
        (integrable_finsetSum Finset.univ fun i _ ↦ hw_diff_int i).const_mul _
      have h_pw : ∀ᵐ z ∂((timeMeasureT T).prod μ),
          ‖φ₂ z.1 z.2 - φ₃ z.1 z.2‖ ^ 2 ≤ w_err z + tail_ind z := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
          with z hz
        by_cases hR : ‖Xκ z.1 z.2‖ ≤ R
        · have h1 : ‖φ₂ z.1 z.2 - φ₃ z.1 z.2‖ ≤
              (max M_R 1) * ∑ i : Fin p, |w_avg i z.1 z.2 - w_raw i z.1 z.2| := by
            dsimp only [φ₂, φ₃]
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
            have hgr : MF + (LF : ℝ) * ‖Xκ z.1 z.2‖ ≤ max M_R 1 :=
              (add_le_add_right (mul_le_mul_of_nonneg_left hR LF.coe_nonneg) MF).trans
                (le_max_left M_R 1)
            exact mul_le_mul_of_nonneg_right
              ((hF_grow z.1 hz.2 _ (hpts_mem i)).trans hgr) (abs_nonneg _)
          have h2 : (∑ i : Fin p, |w_avg i z.1 z.2 - w_raw i z.1 z.2|) ^ 2 ≤
              (p : ℝ) * ∑ i : Fin p, (w_avg i z.1 z.2 - w_raw i z.1 z.2) ^ 2 := by
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
              (fun _ ↦ (1 : ℝ)) (fun i ↦ |w_avg i z.1 z.2 - w_raw i z.1 z.2|)
            simpa [sq_abs] using hcs
          have h3 : ‖φ₂ z.1 z.2 - φ₃ z.1 z.2‖ ^ 2 ≤ w_err z := by
            calc ‖φ₂ z.1 z.2 - φ₃ z.1 z.2‖ ^ 2
                ≤ ((max M_R 1) * ∑ i : Fin p, |w_avg i z.1 z.2 - w_raw i z.1 z.2|) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ = (max M_R 1) ^ 2 * (∑ i : Fin p, |w_avg i z.1 z.2 - w_raw i z.1 z.2|) ^ 2 :=
                  by ring
              _ ≤ (max M_R 1) ^ 2 *
                  ((p : ℝ) * ∑ i : Fin p, (w_avg i z.1 z.2 - w_raw i z.1 z.2) ^ 2) :=
                  mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
              _ = w_err z := by dsimp [w_err]; ring
          exact h3.trans (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ hg_tail_nn _) z))
        · have h_big : R < ‖Xκ z.1 z.2‖ := not_le.mp hR
          have h1 := h_bd_23 z.1 hz z.2
          have h2 : ‖φ₂ z.1 z.2 - φ₃ z.1 z.2‖ ^ 2 ≤ g_tail z := by
            have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
            have h0 := sq_nonneg (MF - (LF : ℝ) * ‖Xκ z.1 z.2‖)
            rw [sub_sq] at h0
            rw [mul_pow, add_sq] at hsq
            dsimp only [g_tail]; linarith
          rw [show tail_ind z = g_tail z from
            Set.indicator_of_mem (show z ∈ {z | R < ‖Xκ z.1 z.2‖} from h_big) _]
          have hnn : 0 ≤ w_err z :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg _))
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          linarith
      obtain ⟨h_int, h_le⟩ := hCS_int (hφ2_pred.sub hφ3_pred)
        (hφ_sub_int hφ2_pred hφ3_pred (fun s hs ω ↦ (hφ_bd hs ω).2.1)
          (fun s hs ω ↦ (hφ_bd hs ω).2.2.1)) (hw_err_int.add htail_int) h_pw
      refine ⟨h_int, h_le.trans_lt ?_⟩
      -- Split each `∫ (w_avg i - w_raw i)²` into cell 0 `(0, Δ]` + tail `(Δ, T]`
      have h_each (i : Fin p) :
          ∫ z, (w_avg i z.1 z.2 - w_raw i z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ) ≤
            (Δ : ℝ) + δ_w := by
        let w0 : ℝ≥0 → Ω → ℝ := shiftedCellAvg T N (w_raw i) 0
        have hw0_eq (z : ℝ≥0 × Ω) (hgt : Δ < z.1) : w_avg i z.1 z.2 = w0 z.1 z.2 := by
          dsimp only [w_avg, w0, shiftedCellAvg]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk0 : k.val = 0
          · have hnot : z.1 ∉ Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ) := by
              intro hm; have hle := hm.2; rw [hk0] at hle
              simp only [zero_add, Nat.cast_one, one_mul] at hle; exact not_le.mpr hgt hle
            rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot]
          · simp [shiftedCellAvgVal, hk0]
        have h_cell0 : ∀ᵐ z ∂((timeMeasureT T).prod μ),
            (w_avg i z.1 z.2 - w_raw i z.1 z.2) ^ 2 ≤
              (Ioc (0 : ℝ≥0) Δ).indicator (fun _ ↦ (1 : ℝ)) z.1 +
              (w0 z.1 z.2 - w_raw i z.1 z.2) ^ 2 := by
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
            with z hz
          by_cases hgt : Δ < z.1
          · rw [hw0_eq z hgt, Set.indicator_of_notMem (fun hm ↦ not_le.mpr hgt hm.2), zero_add]
          · have hmem0 : z.1 ∈ Ioc (0 : ℝ≥0) Δ := ⟨hz.1, not_lt.mp hgt⟩
            rw [Set.indicator_of_mem hmem0]
            have h1 := hw_avg_bds hz i z.2
            have h2 := hw_raw_bds i z.1 z.2
            have hsq := sq_sub_le_one_of_Icc h1 h2
            linarith [sq_nonneg (w0 z.1 z.2 - w_raw i z.1 z.2)]
        have hi_l : Integrable (fun z : ℝ≥0 × Ω ↦ (w_avg i z.1 z.2 - w_raw i z.1 z.2) ^ 2)
            ((timeMeasureT T).prod μ) :=
          Integrable.of_bound
            ((((hw_avg_pred i).sub (hw_raw_pred i)).pow 2).mono
              ℱ.predictable_le_prod).aestronglyMeasurable 1
            ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono
              fun z hz ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                exact sq_sub_le_one_of_Icc (hw_avg_bds hz i z.2) (hw_raw_bds i z.1 z.2))
        have hi_0 : Integrable (fun z : ℝ≥0 × Ω ↦
            (Ioc (0 : ℝ≥0) Δ).indicator (fun _ ↦ (1 : ℝ)) z.1) ((timeMeasureT T).prod μ) :=
          ((integrable_const (1 : ℝ)).indicator measurableSet_Ioc).comp_fst
            (μ := timeMeasureT T) (ν := μ)
        have hi_w0 : Integrable (fun z : ℝ≥0 × Ω ↦ (w0 z.1 z.2 - w_raw i z.1 z.2) ^ 2)
            ((timeMeasureT T).prod μ) := by
          refine Integrable.of_bound
            (((isStronglyPredictable_shiftedCellAvg T N (hw_raw_pred i) 0).sub (hw_raw_pred i))
              |>.pow 2 |>.mono ℱ.predictable_le_prod).aestronglyMeasurable 1 ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
            with z hz
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          obtain ⟨k, hk⟩ := hcell_mem_of_Ioc hz
          have hw0_b := shiftedCellAvgVal_bounds T hN_pos (hw_raw_pred i)
            (fun s ω' ↦ (hw_raw_bds i s ω').1) (fun s ω' ↦ (hw_raw_bds i s ω').2)
            le_rfl zero_le_one k z.2
          have hw0_v : w0 z.1 z.2 = shiftedCellAvgVal T N (w_raw i) 0 k z.2 := by
            dsimp only [w0, shiftedCellAvg]
            rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Set.indicator_of_notMem
              (fun h ↦ hcell_disj_t hk' h hk) _) (fun h ↦ absurd (Finset.mem_univ k) h)]
            exact Set.indicator_of_mem hk _
          rw [hw0_v]
          exact sq_sub_le_one_of_Icc hw0_b (hw_raw_bds i z.1 z.2)
        have hmono := integral_mono_ae (hw_diff_int i) (hi_0.add hi_w0) h_cell0
        have hadd_eq : ∫ z, ((Ioc (0 : ℝ≥0) Δ).indicator (fun _ ↦ (1 : ℝ)) z.1 +
            (w0 z.1 z.2 - w_raw i z.1 z.2) ^ 2) ∂((timeMeasureT T).prod μ) =
            (∫ z, (Ioc (0 : ℝ≥0) Δ).indicator (fun _ ↦ (1 : ℝ)) z.1 ∂((timeMeasureT T).prod μ)) +
            ∫ z, (w0 z.1 z.2 - w_raw i z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ) :=
          integral_add hi_0 hi_w0
        change ∫ z, (w_avg i z.1 z.2 - w_raw i z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ) ≤
          ∫ z, ((Ioc (0 : ℝ≥0) Δ).indicator (fun _ ↦ (1 : ℝ)) z.1 +
            (w0 z.1 z.2 - w_raw i z.1 z.2) ^ 2) ∂((timeMeasureT T).prod μ) at hmono
        rw [hadd_eq] at hmono
        have h_i0_val : ∫ z, (Ioc (0 : ℝ≥0) Δ).indicator (fun _ ↦ (1 : ℝ)) z.1
            ∂((timeMeasureT T).prod μ) = (Δ : ℝ) := by
          rw [MeasureTheory.integral_prod _ hi_0]
          simp only [integral_const, probReal_univ, one_smul]
          rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real, timeMeasureT, Measure.restrict_apply measurableSet_Ioc,
            Set.Ioc_inter_Ioc, max_self, min_eq_left (by exact_mod_cast hΔ_le_T),
            MathFin.ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
            ENNReal.toReal_ofReal hΔ_pos.le]
        have h_iw0_lt : ∫ z, (w0 z.1 z.2 - w_raw i z.1 z.2) ^ 2
            ∂((timeMeasureT T).prod μ) < δ_w := by
          have hNi : N_w i ≤ N := (Finset.le_sup (f := N_w) (Finset.mem_univ i)).trans
            ((le_max_left _ _).trans (le_max_left _ _))
          have h := hNw i N hNi
          have htrim : ∫ z, (w_raw i z.1 z.2 - w0 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ) =
              ∫ z, (w_raw i z.1 z.2 - w0 z.1 z.2) ^ 2 ∂trimMeasureT (μ := μ) T ℱ :=
            integral_trim (μ := (timeMeasureT T).prod μ) ℱ.predictable_le_prod
              (((hw_raw_pred i).sub (isStronglyPredictable_shiftedCellAvg T N (hw_raw_pred i) 0))
                |>.pow 2)
          have heq : (fun z : ℝ≥0 × Ω ↦ (w0 z.1 z.2 - w_raw i z.1 z.2) ^ 2) =
              fun z ↦ (w_raw i z.1 z.2 - w0 z.1 z.2) ^ 2 := by ext z; ring
          rw [heq, htrim]; exact h
        linarith
      have h_sum_err : ∫ z, w_err z ∂((timeMeasureT T).prod μ) ≤
          (p : ℝ) ^ 2 * (max M_R 1) ^ 2 * ((Δ : ℝ) + δ_w) := by
        dsimp only [w_err]
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hw_diff_int i]
        calc (p : ℝ) * (max M_R 1) ^ 2 * ∑ i : Fin p,
              ∫ z, (w_avg i z.1 z.2 - w_raw i z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ)
            ≤ (p : ℝ) * (max M_R 1) ^ 2 * ∑ _i : Fin p, ((Δ : ℝ) + δ_w) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h_each i)
                (mul_nonneg (Nat.cast_nonneg p) (sq_nonneg _))
          _ = (p : ℝ) ^ 2 * (max M_R 1) ^ 2 * ((Δ : ℝ) + δ_w) := by simp; ring
      have hadd_wt := integral_add hw_err_int htail_int
      rw [show (∫ z, (w_err + tail_ind) z ∂((timeMeasureT T).prod μ)) = _ from hadd_wt, mul_add]
      have h_d_val : (T : ℝ) * ((p : ℝ) ^ 2 * (max M_R 1) ^ 2 * δ_w) = ε / 1000 := by
        dsimp only [δ_w]
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
        have hm_ne : max M_R 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_right M_R 1)).ne'
        field_simp [hT_pos.ne', hp_ne, hm_ne]
      have h_t_lt : (T : ℝ) * ∫ z, tail_ind z ∂((timeMeasureT T).prod μ) < ε / 1000 := by
        have := mul_lt_mul_of_pos_left htail_lt hT_pos
        field_simp [hT_pos.ne'] at this ⊢; linarith
      have h_w_le : (T : ℝ) * ∫ z, w_err z ∂((timeMeasureT T).prod μ) < 2 * (ε / 1000) := by
        have := mul_le_mul_of_nonneg_left h_sum_err hT_pos.le
        linarith
      linarith
    -- **Term A (cycling cell cancellation):** `6 * ∫ ω, ‖∫ (φ₁ - φ₂)‖²`
    -- split into complete + partial cells
    let q_t : ℕ := Nat.floor ((t : ℝ) / (Δ : ℝ))
    let t_comp : ℝ≥0 := (min q_t N : ℕ) * Δ
    have ht_comp_le : t_comp ≤ t := by
      have hq : (q_t : ℝ) ≤ (t : ℝ) / (Δ : ℝ) :=
        Nat.floor_le (div_nonneg (NNReal.coe_nonneg t) hΔ_pos.le)
      have h1 : ((min q_t N : ℕ) : ℝ) ≤ (t : ℝ) / (Δ : ℝ) :=
        (Nat.cast_le.mpr (Nat.min_le_left q_t N)).trans hq
      have h2 : ((min q_t N : ℕ) : ℝ) * (Δ : ℝ) ≤ (t : ℝ) := (le_div_iff₀ hΔ_pos).mp h1
      exact_mod_cast h2
    have ht_comp_le_T : t_comp ≤ T := ht_comp_le.trans ht
    have ht_sub_le_Δ : (t : ℝ) - (t_comp : ℝ) ≤ (Δ : ℝ) := by
      by_cases hqN : q_t ≤ N
      · rw [show t_comp = q_t * Δ by simp [t_comp, min_eq_left hqN]]
        have hlt := Nat.lt_floor_add_one ((t : ℝ) / (Δ : ℝ))
        have hmul := (div_lt_iff₀ hΔ_pos).mp hlt
        change (t : ℝ) - (q_t : ℝ) * (Δ : ℝ) ≤ (Δ : ℝ)
        linarith
      · have hN_le : N ≤ q_t := (not_le.mp hqN).le
        have htc_T : t_comp = T := by
          simp [t_comp, min_eq_right hN_le, hNΔ]
        have ht_eq : t = T := le_antisymm ht (htc_T ▸ ht_comp_le)
        rw [htc_T, ht_eq, sub_self]; exact hΔ_pos.le
    -- Complete-cells integral error bound via exact anchor cancellation
    have hA_comp : Integrable (fun ω ↦
          ‖∫ s in Ioc (0 : ℝ≥0) t_comp, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2) μ ∧
        6 * ∫ ω, ‖∫ s in Ioc (0 : ℝ≥0) t_comp, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2 ∂μ <
          216 * (ε / 1000) := by
      let E1 : ℝ≥0 → Ω → ℝ := fun _ _ ↦ ε_u
      let E2 : ℝ≥0 → Ω → ℝ := fun s ω ↦
        ({z : ℝ≥0 × Ω | R < ‖Xκ z.1 z.2‖}).indicator
          (fun z ↦ 2 * (MF + (LF : ℝ) * ‖Xκ z.1 z.2‖)) (s, ω)
      let E3 : ℝ≥0 → Ω → ℝ := fun s ω ↦
        ∑ k : Fin N, (Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)).indicator
          (fun _ ↦ (LF : ℝ) * ‖Xκ s ω - Xκ (k.val * Δ) ω‖) s
      have hE_pt (ω : Ω)
          (h1 : IntegrableOn (fun s ↦ φ₁ s ω) (Ioc (0 : ℝ≥0) T) timeMeasure)
          (h2 : IntegrableOn (fun s ↦ φ₂ s ω) (Ioc (0 : ℝ≥0) T) timeMeasure)
          (hX_i : IntegrableOn (fun s ↦ ‖Xκ s ω‖) (Ioc (0 : ℝ≥0) T) timeMeasure)
          (hE_int : IntegrableOn (fun s ↦ E1 s ω + E2 s ω + E3 s ω)
            (Ioc (0 : ℝ≥0) T) timeMeasure) :
          ‖∫ s in Ioc (0 : ℝ≥0) t_comp, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ≤
            2 * ∫ s in Ioc (0 : ℝ≥0) T, (E1 s ω + E2 s ω + E3 s ω) ∂timeMeasure := by
        let M_k : ℕ := min q_t N
        have hIoc_union : Ioc (0 : ℝ≥0) t_comp =
            ⋃ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < M_k),
              Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ) := by
          ext s; simp only [mem_Ioc, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hs0, hst⟩
            have hM_pos : 0 < M_k := by
              by_contra h0
              have hMk0 : M_k = 0 := Nat.eq_zero_of_not_pos h0
              have htc0 : t_comp = 0 := by
                change (M_k : ℝ≥0) * Δ = 0; rw [hMk0]; simp
              rw [htc0] at hst
              exact not_lt.mpr (hst.trans bot_le) hs0
            obtain ⟨k, hk⟩ := hcell_mem_of_Ioc ⟨hs0, hst.trans ht_comp_le_T⟩
            refine ⟨k, ?_, hk⟩
            by_contra hge; push Not at hge
            have hle : (M_k : ℝ≥0) * Δ ≤ k.val * Δ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hge) bot_le
            exact not_lt.mpr (hst.trans hle) hk.1
          · rintro ⟨k, hk_lt, h1s, h2s⟩
            refine ⟨lt_of_le_of_lt bot_le h1s, h2s.trans ?_⟩
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_lt) bot_le
        have hcell_sub (k : Fin N) : Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ) ⊆ Ioc 0 T :=
          fun s hs ↦ ⟨lt_of_le_of_lt bot_le hs.1, hs.2.trans (by
            rw [← hNΔ]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.isLt) bot_le)⟩
        have hcell_disj : Set.PairwiseDisjoint
            ((Finset.univ.filter (fun k : Fin N ↦ k.val < M_k)) : Set (Fin N))
            (fun k ↦ Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)) := fun k₁ _ k₂ _ hk ↦
          Set.disjoint_left.mpr fun _ h1s h2s ↦ hcell_disj_t hk h1s h2s
        rw [hIoc_union, integral_biUnion_finset (f := fun s ↦ φ₁ s ω - φ₂ s ω)
          _ (fun _ _ ↦ measurableSet_Ioc) hcell_disj
          (fun k _ ↦ (h1.sub h2).mono_set (hcell_sub k))]
        refine (norm_sum_le _ _).trans ?_
        have hcell_bd (k : Fin N) :
            ‖∫ s in Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ), (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ≤
              2 * ∫ s in Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ),
                (E1 s ω + E2 s ω + E3 s ω) ∂timeMeasure := by
          let Ic : Set ℝ≥0 := Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)
          let c_i : Fin p → E := fun i ↦ F (k.val * Δ) (Xκ (k.val * Δ) ω) (pts i)
          have hIc_fin : timeMeasure Ic ≠ ⊤ := by
            rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top.ne
          have hIc_vol : (timeMeasure Ic).toReal = (Δ : ℝ) := by
            rw [MathFin.ItoIntegralL2.timeMeasure_Ioc, ENNReal.toReal_ofReal]
            · push_cast; ring
            · push_cast; linarith
          have h_D_le (i : Fin p) {s : ℝ≥0} (hs : s ∈ Ic) :
              ‖F s (Xκ s ω) (pts i) - c_i i‖ ≤ E1 s ω + E2 s ω + E3 s ω := by
            have h_tri := norm_add_le
              (F s (Xκ s ω) (pts i) - F (k.val * Δ) (Xκ s ω) (pts i))
              (F (k.val * Δ) (Xκ s ω) (pts i) - c_i i)
            rw [sub_add_sub_cancel] at h_tri
            have h_x : ‖F (k.val * Δ) (Xκ s ω) (pts i) - c_i i‖ ≤
                (LF : ℝ) * ‖Xκ s ω - Xκ (k.val * Δ) ω‖ := by
              have hd := (hF_lip (k.val * Δ) (pts i)).dist_le_mul (Xκ s ω) (Xκ (k.val * Δ) ω)
              simpa only [c_i, dist_eq_norm] using hd
            have h_E3 : E3 s ω = (LF : ℝ) * ‖Xκ s ω - Xκ (k.val * Δ) ω‖ := by
              dsimp only [E3]
              rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Set.indicator_of_notMem
                (fun h ↦ hcell_disj_t hk' h hs) _) (fun h ↦ absurd (Finset.mem_univ k) h),
                Set.indicator_of_mem hs]
            have h_time : ‖F s (Xκ s ω) (pts i) - F (k.val * Δ) (Xκ s ω) (pts i)‖ ≤
                E1 s ω + E2 s ω := by
              by_cases hR : ‖Xκ s ω‖ ≤ R
              · have hd_s : dist s (k.val * Δ) < η := by
                  have h1 : ((k.val * Δ : ℝ≥0) : ℝ) < (s : ℝ) := hs.1
                  have h2 : (s : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) * (Δ : ℝ) := hs.2
                  rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr h1)]
                  push_cast at h1 h2 ⊢; linarith
                have hd : dist ((s, Xκ s ω), pts i) ((k.val * Δ, Xκ s ω), pts i) < η := by
                  simpa [Prod.dist_eq] using hd_s
                have hm1 : ((s, Xκ s ω), pts i) ∈ K_box :=
                  ⟨⟨⟨zero_le, (hcell_sub k hs).2⟩, by simpa [Metric.mem_closedBall] using hR⟩,
                    hpts_mem i⟩
                have hm2 : ((k.val * Δ, Xκ s ω), pts i) ∈ K_box :=
                  ⟨⟨⟨zero_le, by
                      rw [← hNΔ]
                      exact mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) bot_le⟩,
                    by simpa [Metric.mem_closedBall] using hR⟩, hpts_mem i⟩
                have hlt : ‖F s (Xκ s ω) (pts i) - F (k.val * Δ) (Xκ s ω) (pts i)‖ < ε_u := by
                  simpa [dist_eq_norm] using hη _ hm1 _ hm2 hd
                dsimp only [E1]
                linarith [Set.indicator_nonneg (s := {z : ℝ≥0 × Ω | R < ‖Xκ z.1 z.2‖})
                  (f := fun z ↦ 2 * (MF + (LF : ℝ) * ‖Xκ z.1 z.2‖))
                  (fun z _ ↦ by positivity) (s, ω)]
              · have h_big : (s, ω) ∈ {z : ℝ≥0 × Ω | R < ‖Xκ z.1 z.2‖} := not_le.mp hR
                have h_g1 := hF_grow s (hcell_sub k hs).2 (Xκ s ω) (hpts_mem i)
                have hk_le : k.val * Δ ≤ T := by
                  rw [← hNΔ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) bot_le
                have h_g2 := hF_grow (k.val * Δ) hk_le (Xκ s ω) (hpts_mem i)
                dsimp only [E2]
                rw [Set.indicator_of_mem h_big]
                linarith [norm_sub_le (F s (Xκ s ω) (pts i)) (F (k.val * Δ) (Xκ s ω) (pts i)),
                  hε_u_pos]
            rw [h_E3]; linarith
          -- Express `∫_{Ic} φ₁` and `∫_{Ic} φ₂` as sums over `i : Fin p` and cancel `∑ w_i Δ c_i`
          let Iki : Fin p → Set ℝ≥0 := fun i ↦ {s | (s, ω) ∈ cyclingCell T w k i}
          have hIki_meas (i : Fin p) : MeasurableSet (Iki i) :=
            (ℱ.predictable_le_prod _ (cyclingCell_measurableSet_predictable T hw_meas hw_nn k i))
              |>.preimage measurable_prodMk_right
          have hIki_sub (i : Fin p) : Iki i ⊆ Ic :=
            fun s hs ↦ cyclingCell_subset_gridCell T hw_nn hw_sum k i hs
          have hIki_disj : Pairwise fun i j ↦ Disjoint (Iki i) (Iki j) := fun i j hij ↦
            Set.disjoint_left.mpr fun s h1s h2s ↦
              Set.disjoint_left.mp (cyclingCell_disjoint T hw_nn hw_sum
                (fun h ↦ hij (congrArg Prod.snd h))) h1s h2s
          have hIki_union : (⋃ i : Fin p, Iki i) = Ic := by
            ext s; constructor
            · rintro hs; obtain ⟨i, hi⟩ := mem_iUnion.mp hs; exact hIki_sub i hi
            · intro hs
              obtain ⟨k', i', hmem⟩ := exists_mem_cyclingCell T hp hN_pos hw_nn hw_sum
                (hcell_sub k hs) ω
              have hk_eq : k' = k := by
                by_contra hne
                exact hcell_disj_t hne (cyclingCell_subset_gridCell T hw_nn hw_sum k' i' hmem) hs
              subst hk_eq; exact mem_iUnion.mpr ⟨i', hmem⟩
          have hIki_vol (i : Fin p) : (timeMeasure (Iki i)).toReal = (Δ : ℝ) * w i k ω :=
            timeMeasure_cyclingCell_slice T hw_nn k i ω
          have hφ1_sum : ∫ s in Ic, φ₁ s ω ∂timeMeasure =
              ∑ i : Fin p, ∫ s in Iki i, F s (Xκ s ω) (pts i) ∂timeMeasure := by
            have h1_c := h1.mono_set (hcell_sub k)
            rw [← hIki_union, integral_iUnion hIki_meas hIki_disj (by rwa [hIki_union])]
            rw [tsum_fintype]
            refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun (hIki_meas i) fun s hs ↦ ?_
            dsimp only [φ₁]
            rw [apply_cyclingControl_eq_sum (fun a ↦ F s (Xκ s ω) a) T hp hN_pos pts hw_nn hw_sum
              (hcell_sub k (hIki_sub i hs)) ω]
            rw [Finset.sum_eq_single k]
            · rw [Finset.sum_eq_single i]
              · rw [Set.indicator_of_mem (show (s, ω) ∈ cyclingCell T w k i from hs)]
              · intro i' _ hi'
                exact Set.indicator_of_notMem (Set.disjoint_left.mp (cyclingCell_disjoint T
                  hw_nn hw_sum (fun h ↦ hi' (congrArg Prod.snd h).symm)) hs) _
              · intro h; exact absurd (Finset.mem_univ i) h
            · intro k' _ hk'
              refine Finset.sum_eq_zero fun i' _ ↦ Set.indicator_of_notMem
                (Set.disjoint_left.mp (cyclingCell_disjoint T hw_nn hw_sum
                  (fun h ↦ hk' (congrArg Prod.fst h).symm)) hs) _
            · intro h; exact absurd (Finset.mem_univ k) h
          have hi_int (i : Fin p) :
              IntegrableOn (fun s ↦ F s (Xκ s ω) (pts i)) Ic timeMeasure :=
            ((integrableOn_const hIc_fin).add
              ((hX_i.mono_set (hcell_sub k)).const_mul (LF : ℝ))).mono'
              (((hφi_pred i).mono ℱ.predictable_le_prod).comp_measurable
                measurable_prodMk_right).aestronglyMeasurable
              ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
                hF_grow s (hcell_sub k hs).2 (Xκ s ω) (hpts_mem i))
          have hφ2_sum : ∫ s in Ic, φ₂ s ω ∂timeMeasure =
              ∑ i : Fin p, w i k ω • ∫ s in Ic, F s (Xκ s ω) (pts i) ∂timeMeasure := by
            rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs ↦
              Finset.sum_congr rfl fun i _ ↦ by rw [hw_avg_eq_w k hs i ω])]
            rw [integral_finsetSum (f := fun i s ↦ w i k ω • F s (Xκ s ω) (pts i))
              Finset.univ fun i _ ↦ (hi_int i).smul (w i k ω)]
            exact Finset.sum_congr rfl fun i _ ↦ integral_smul _ _
          have h_cancel_sum :
              ∫ s in Ic, (φ₁ s ω - φ₂ s ω) ∂timeMeasure =
                ∑ i : Fin p,
                  (∫ s in Iki i, (F s (Xκ s ω) (pts i) - c_i i) ∂timeMeasure -
                   w i k ω • ∫ s in Ic, (F s (Xκ s ω) (pts i) - c_i i) ∂timeMeasure) := by
            rw [integral_sub (h1.mono_set (hcell_sub k)) (h2.mono_set (hcell_sub k)),
              hφ1_sum, hφ2_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hIki_fin : timeMeasure (Iki i) ≠ ⊤ :=
              ((measure_mono (hIki_sub i)).trans_lt hIc_fin.lt_top).ne
            have hc_i_1 : ∫ _s in Iki i, c_i i ∂timeMeasure = ((Δ : ℝ) * w i k ω) • c_i i := by
              rw [setIntegral_const, Measure.real, hIki_vol i]
            have hc_i_2 : w i k ω • ∫ _s in Ic, c_i i ∂timeMeasure =
                ((Δ : ℝ) * w i k ω) • c_i i := by
              rw [setIntegral_const, Measure.real, hIc_vol, smul_smul, mul_comm]
            have h_sub1 : ∫ s in Iki i, (F s (Xκ s ω) (pts i) - c_i i) ∂timeMeasure =
                ∫ s in Iki i, F s (Xκ s ω) (pts i) ∂timeMeasure -
                  ((Δ : ℝ) * w i k ω) • c_i i := by
              rw [integral_sub ((hi_int i).mono_set (hIki_sub i)) (integrableOn_const hIki_fin),
                hc_i_1]
            have h_sub2 : w i k ω • ∫ s in Ic, (F s (Xκ s ω) (pts i) - c_i i) ∂timeMeasure =
                w i k ω • ∫ s in Ic, F s (Xκ s ω) (pts i) ∂timeMeasure -
                  ((Δ : ℝ) * w i k ω) • c_i i := by
              rw [integral_sub (hi_int i) (integrableOn_const hIc_fin), smul_sub, hc_i_2]
            rw [h_sub1, h_sub2]; abel
          rw [h_cancel_sum]
          calc ‖∑ i : Fin p,
                  (∫ s in Iki i, (F s (Xκ s ω) (pts i) - c_i i) ∂timeMeasure -
                   w i k ω • ∫ s in Ic, (F s (Xκ s ω) (pts i) - c_i i) ∂timeMeasure)‖
              ≤ ∑ i : Fin p, (∫ s in Iki i, (E1 s ω + E2 s ω + E3 s ω) ∂timeMeasure +
                  w i k ω * ∫ s in Ic, (E1 s ω + E2 s ω + E3 s ω) ∂timeMeasure) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
                have hIki_fin : timeMeasure (Iki i) ≠ ⊤ :=
                  ((measure_mono (hIki_sub i)).trans_lt hIc_fin.lt_top).ne
                refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
                · exact (norm_integral_le_integral_norm _).trans
                    (setIntegral_mono_on
                      (((hi_int i).mono_set (hIki_sub i)).sub (integrableOn_const hIki_fin)).norm
                      ((hE_int.mono_set (hcell_sub k)).mono_set (hIki_sub i))
                      (hIki_meas i) fun s hs ↦ h_D_le i (hIki_sub i hs))
                · rw [norm_smul, Real.norm_of_nonneg (hw_nn i k ω)]
                  exact mul_le_mul_of_nonneg_left
                    ((norm_integral_le_integral_norm _).trans
                      (setIntegral_mono_on ((hi_int i).sub (integrableOn_const hIc_fin)).norm
                        (hE_int.mono_set (hcell_sub k))
                        measurableSet_Ioc fun s hs ↦ h_D_le i hs))
                    (hw_nn i k ω)
            _ = (∫ s in Ic, (E1 s ω + E2 s ω + E3 s ω) ∂timeMeasure) +
                (∑ i : Fin p, w i k ω) *
                  ∫ s in Ic, (E1 s ω + E2 s ω + E3 s ω) ∂timeMeasure := by
                rw [Finset.sum_add_distrib, ← Finset.sum_mul]
                congr 1
                rw [← hIki_union, integral_iUnion hIki_meas hIki_disj
                  (by rw [hIki_union]; exact hE_int.mono_set (hcell_sub k)), tsum_fintype]
            _ = 2 * ∫ s in Ic, (E1 s ω + E2 s ω + E3 s ω) ∂timeMeasure := by
                rw [hw_sum k ω, one_mul]; ring
        calc ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < M_k),
              ‖∫ s in Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ), (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖
            ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.val < M_k),
              2 * ∫ s in Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ),
                (E1 s ω + E2 s ω + E3 s ω) ∂timeMeasure :=
              Finset.sum_le_sum fun k _ ↦ hcell_bd k
          _ = 2 * ∫ s in Ioc (0 : ℝ≥0) t_comp, (E1 s ω + E2 s ω + E3 s ω) ∂timeMeasure := by
              rw [← Finset.mul_sum, ← integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc)
                hcell_disj (fun k _ ↦ hE_int.mono_set (hcell_sub k)), ← hIoc_union]
          _ ≤ 2 * ∫ s in Ioc (0 : ℝ≥0) T, (E1 s ω + E2 s ω + E3 s ω) ∂timeMeasure := by
              refine mul_le_mul_of_nonneg_left
                (setIntegral_mono_set hE_int (ae_of_all _ fun s ↦
                  add_nonneg (add_nonneg hε_u_pos.le
                    (Set.indicator_nonneg (fun _ _ ↦ by positivity) _))
                    (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _))
                  (Eventually.of_forall (Ioc_subset_Ioc_right ht_comp_le_T)))
                (by norm_num)
      have hE1_sq : Integrable (fun z : ℝ≥0 × Ω ↦ (E1 z.1 z.2) ^ 2) ((timeMeasureT T).prod μ) :=
        integrable_const (ε_u ^ 2)
      have hE2_sm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ E2 z.1 z.2) :=
        ((continuous_const.mul (continuous_const.add
          (continuous_const.mul continuous_norm))).comp_stronglyMeasurable
          (hX_pred.mono ℱ.predictable_le_prod)).indicator htail_m
      have hE2_sq_le (z : ℝ≥0 × Ω) : (E2 z.1 z.2) ^ 2 ≤ tail_ind z := by
        dsimp only [E2, tail_ind, g_tail]
        by_cases hbig : R < ‖Xκ z.1 z.2‖
        · have hmem : z ∈ {w : ℝ≥0 × Ω | R < ‖Xκ w.1 w.2‖} := hbig
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
          nlinarith [sq_nonneg (MF - (LF : ℝ) * ‖Xκ z.1 z.2‖)]
        · have hnot : z ∉ {w : ℝ≥0 × Ω | R < ‖Xκ w.1 w.2‖} := hbig
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot]; norm_num
      have hE2_sq : Integrable (fun z : ℝ≥0 × Ω ↦ (E2 z.1 z.2) ^ 2) ((timeMeasureT T).prod μ) :=
        htail_int.mono' (hE2_sm.pow 2).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hE2_sq_le z)
      have hE3_sm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ E3 z.1 z.2) :=
        Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
          ((continuous_const.mul continuous_norm).comp_stronglyMeasurable
            ((hX_pred.mono ℱ.predictable_le_prod).sub
              (((hX_pred.mono ℱ.predictable_le_prod).comp_measurable
                (measurable_const.prodMk measurable_snd))))).indicator
            (measurableSet_Ioc.preimage measurable_fst)
      have hE3_sq : Integrable (fun z : ℝ≥0 × Ω ↦ (E3 z.1 z.2) ^ 2) ((timeMeasureT T).prod μ) := by
        have hdom_k (k : Fin N) : Integrable (fun z : ℝ≥0 × Ω ↦
            (Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)).indicator
              (fun _ ↦ 2 * (LF : ℝ) ^ 2 * (‖Xκ z.1 z.2‖ ^ 2 + ‖Xκ (k.val * Δ) z.2‖ ^ 2)) z.1)
            ((timeMeasureT T).prod μ) := by
          have hkT : k.val * Δ ≤ T := by
            rw [← hNΔ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) bot_le
          have h2 : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Xκ (k.val * Δ) z.2‖ ^ 2)
              ((timeMeasureT T).prod μ) :=
            (hX_mem _ hkT).norm.integrable_sq.comp_snd (μ := timeMeasureT T)
          refine (((hX_sq_int_prod.add h2).const_mul (2 * (LF : ℝ) ^ 2))).mono'
            ((((hX_sq_int_prod.add h2).const_mul (2 * (LF : ℝ) ^ 2)).aestronglyMeasurable).indicator
              (measurableSet_Ioc.preimage measurable_fst))
            (ae_of_all _ fun z ↦ by
              by_cases hz : z.1 ∈ Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)
              · simp only [Set.indicator_of_mem hz]
                exact (Real.norm_of_nonneg (by positivity)).le
              · simp only [Set.indicator_of_notMem hz, norm_zero]
                exact mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        refine (integrable_finsetSum Finset.univ fun k _ ↦ hdom_k k).mono'
          (hE3_sm.pow 2).aestronglyMeasurable ?_
        filter_upwards
          [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with z hz
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        obtain ⟨k₀, hk₀⟩ := hcell_mem_of_Ioc hz
        have hE3_val : E3 z.1 z.2 = (LF : ℝ) * ‖Xκ z.1 z.2 - Xκ (k₀.val * Δ) z.2‖ := by
          dsimp only [E3]
          rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ Set.indicator_of_notMem
            (fun h ↦ hcell_disj_t hk h hk₀) _) (fun h ↦ absurd (Finset.mem_univ k₀) h),
            Set.indicator_of_mem hk₀]
        rw [hE3_val]
        refine le_trans ?_ (Finset.single_le_sum (fun k _ ↦
          Set.indicator_nonneg (fun _ _ ↦ by positivity) _) (Finset.mem_univ k₀))
        rw [Set.indicator_of_mem hk₀]
        have ht_sub := norm_sub_le (Xκ z.1 z.2) (Xκ (k₀.val * Δ) z.2)
        have hsq_sub : ‖Xκ z.1 z.2 - Xκ (k₀.val * Δ) z.2‖ ^ 2 ≤
            2 * (‖Xκ z.1 z.2‖ ^ 2 + ‖Xκ (k₀.val * Δ) z.2‖ ^ 2) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg _) ht_sub 2
          nlinarith [sq_nonneg (‖Xκ z.1 z.2‖ - ‖Xκ (k₀.val * Δ) z.2‖)]
        calc ((LF : ℝ) * ‖Xκ z.1 z.2 - Xκ (k₀.val * Δ) z.2‖) ^ 2
            = (LF : ℝ) ^ 2 * ‖Xκ z.1 z.2 - Xκ (k₀.val * Δ) z.2‖ ^ 2 := by ring
          _ ≤ (LF : ℝ) ^ 2 * (2 * (‖Xκ z.1 z.2‖ ^ 2 + ‖Xκ (k₀.val * Δ) z.2‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hsq_sub (sq_nonneg _)
          _ = 2 * (LF : ℝ) ^ 2 * (‖Xκ z.1 z.2‖ ^ 2 + ‖Xκ (k₀.val * Δ) z.2‖ ^ 2) := by ring
      have hE3_int_le : ∫ z, (E3 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ) ≤
          (T : ℝ) * (LF : ℝ) ^ 2 * Cinc * (Δ : ℝ) := by
        rw [MeasureTheory.integral_prod _ hE3_sq]
        calc ∫ s in Ioc (0 : ℝ≥0) T, ∫ ω, (E3 s ω) ^ 2 ∂μ ∂timeMeasure
            ≤ ∫ _s in Ioc (0 : ℝ≥0) T, (LF : ℝ) ^ 2 * Cinc * (Δ : ℝ) ∂timeMeasure := by
              have : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) T)) :=
                ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
              refine integral_mono_ae hE3_sq.integral_prod_left (integrable_const _) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc, hE3_sq.prod_right_ae] with s hs _
              obtain ⟨k₀, hk₀⟩ := hcell_mem_of_Ioc hs
              have hval (ω : Ω) :
                  (E3 s ω) ^ 2 = (LF : ℝ) ^ 2 * ‖Xκ s ω - Xκ (k₀.val * Δ) ω‖ ^ 2 := by
                dsimp only [E3]
                rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ Set.indicator_of_notMem
                  (fun h ↦ hcell_disj_t hk h hk₀) _) (fun h ↦ absurd (Finset.mem_univ k₀) h),
                  Set.indicator_of_mem hk₀]; ring
              simp_rw [hval, integral_const_mul]
              have hinc := hX_inc (k₀.val * Δ) s hk₀.1.le hs.2
              have hdiff : (s : ℝ) - ((k₀.val * Δ : ℝ≥0) : ℝ) ≤ (Δ : ℝ) := by
                have h2 : (s : ℝ) ≤ ((k₀.val + 1 : ℕ) : ℝ) * (Δ : ℝ) := hk₀.2
                push_cast at h2 ⊢; linarith
              calc (LF : ℝ) ^ 2 * ∫ ω, ‖Xκ s ω - Xκ (k₀.val * Δ) ω‖ ^ 2 ∂μ
                  ≤ (LF : ℝ) ^ 2 * (Cinc * ((s : ℝ) - ((k₀.val * Δ : ℝ≥0) : ℝ))) :=
                    mul_le_mul_of_nonneg_left hinc (sq_nonneg _)
                _ ≤ (LF : ℝ) ^ 2 * (Cinc * (Δ : ℝ)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff hCinc) (sq_nonneg _)
                _ = (LF : ℝ) ^ 2 * Cinc * (Δ : ℝ) := by ring
          _ = (T : ℝ) * (LF : ℝ) ^ 2 * Cinc * (Δ : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real,
                MathFin.ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
                ENNReal.toReal_ofReal hT_pos.le]; ring
      have hE_sum_sq : Integrable (fun z : ℝ≥0 × Ω ↦
          3 * ((E1 z.1 z.2) ^ 2 + (E2 z.1 z.2) ^ 2 + (E3 z.1 z.2) ^ 2))
          ((timeMeasureT T).prod μ) :=
        ((hE1_sq.add hE2_sq).add hE3_sq).const_mul 3
      have hE_sum_int : Integrable (fun z : ℝ≥0 × Ω ↦ E1 z.1 z.2 + E2 z.1 z.2 + E3 z.1 z.2)
          ((timeMeasureT T).prod μ) :=
        ((integrable_const _).add
          (((memLp_two_iff_integrable_sq hE2_sm.aestronglyMeasurable).mpr
            (hE2_sq.congr (ae_of_all _ fun _ ↦ by simp))).integrable one_le_two))
          |>.add
          (((memLp_two_iff_integrable_sq hE3_sm.aestronglyMeasurable).mpr
            (hE3_sq.congr (ae_of_all _ fun _ ↦ by simp))).integrable one_le_two)
      have hX_norm_int : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Xκ z.1 z.2‖)
          ((timeMeasureT T).prod μ) :=
        ((memLp_two_iff_integrable_sq
          (continuous_norm.comp_stronglyMeasurable
            (hX_pred.mono ℱ.predictable_le_prod)).aestronglyMeasurable).mpr
          hX_sq_int_prod).integrable one_le_two
      have h_pw_comp : ∀ᵐ ω ∂μ,
          ‖∫ s in Ioc (0 : ℝ≥0) t_comp, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2 ≤
            12 * (T : ℝ) * ∫ s in Ioc (0 : ℝ≥0) T,
              ((E1 s ω) ^ 2 + (E2 s ω) ^ 2 + (E3 s ω) ^ 2) ∂timeMeasure := by
        filter_upwards [h_ae_int (hφ1_pred.sub hφ2_pred) h_bd_12,
          h_ae_int hφ1_pred (fun s hs ω ↦ (hφ_bd hs ω).1.trans (by
            have h0 : 0 ≤ (LF : ℝ) * ‖Xκ s ω‖ := mul_nonneg LF.coe_nonneg (norm_nonneg _)
            linarith)),
          h_ae_int hφ2_pred (fun s hs ω ↦ (hφ_bd hs ω).2.1.trans (by
            have h0 : 0 ≤ (LF : ℝ) * ‖Xκ s ω‖ := mul_nonneg LF.coe_nonneg (norm_nonneg _)
            linarith)),
          hX_norm_int.prod_left_ae, hE_sum_int.prod_left_ae, hE_sum_sq.prod_left_ae]
          with ω _ h1 h2 hXi hEi hEsqi
        have hpt := hE_pt ω h1 h2 hXi hEi
        have hm_E : AEStronglyMeasurable (fun s ↦ E1 s ω + E2 s ω + E3 s ω) (timeMeasureT T) :=
          hEi.aestronglyMeasurable
        have hlp_E : MemLp (fun s ↦ E1 s ω + E2 s ω + E3 s ω) 2 (timeMeasureT T) :=
          (memLp_two_iff_integrable_sq hm_E).mpr <| hEsqi.mono'
            (hm_E.pow 2) (ae_of_all _ fun s ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              nlinarith [sq_nonneg (E1 s ω - E2 s ω), sq_nonneg (E1 s ω - E3 s ω),
                sq_nonneg (E2 s ω - E3 s ω)])
        have hcs := MathFin.sq_integral_le_measureReal_mul hlp_E
        have hvol_T : ((timeMeasureT T) Set.univ).toReal = (T : ℝ) := by
          simp [timeMeasureT, MathFin.ItoIntegralL2.timeMeasure_Ioc]
        rw [hvol_T] at hcs
        have hsq_step : (∫ s in Ioc (0 : ℝ≥0) T, (E1 s ω + E2 s ω + E3 s ω) ∂timeMeasure) ^ 2 ≤
            (T : ℝ) * ∫ s in Ioc (0 : ℝ≥0) T,
              3 * ((E1 s ω) ^ 2 + (E2 s ω) ^ 2 + (E3 s ω) ^ 2) ∂timeMeasure :=
          hcs.trans (mul_le_mul_of_nonneg_left (integral_mono
            (hlp_E.norm.integrable_sq.congr (ae_of_all _ fun _ ↦ by simp))
            hEsqi fun s ↦ by
              nlinarith [sq_nonneg (E1 s ω - E2 s ω), sq_nonneg (E1 s ω - E3 s ω),
                sq_nonneg (E2 s ω - E3 s ω)]) hT_pos.le)
        rw [integral_const_mul] at hsq_step
        calc ‖∫ s in Ioc (0 : ℝ≥0) t_comp, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2
            ≤ (2 * ∫ s in Ioc (0 : ℝ≥0) T, (E1 s ω + E2 s ω + E3 s ω) ∂timeMeasure) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hpt 2
          _ = 4 * (∫ s in Ioc (0 : ℝ≥0) T, (E1 s ω + E2 s ω + E3 s ω) ∂timeMeasure) ^ 2 := by ring
          _ ≤ 12 * (T : ℝ) * ∫ s in Ioc (0 : ℝ≥0) T,
                ((E1 s ω) ^ 2 + (E2 s ω) ^ 2 + (E3 s ω) ^ 2) ∂timeMeasure := by linarith
      have h_rhs_i : Integrable (fun ω ↦ 12 * (T : ℝ) * ∫ s in Ioc (0 : ℝ≥0) T,
          ((E1 s ω) ^ 2 + (E2 s ω) ^ 2 + (E3 s ω) ^ 2) ∂timeMeasure) μ :=
        (((hE1_sq.add hE2_sq).add hE3_sq).integral_prod_right).const_mul _
      have h_lhs_m : AEStronglyMeasurable (fun ω ↦
          ‖∫ s in Ioc (0 : ℝ≥0) t_comp, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2) μ :=
        ((continuous_norm.pow 2).comp_stronglyMeasurable
          (((hφ1_pred.sub hφ2_pred).mono ℱ.predictable_le_prod).integral_prod_left))
          |>.aestronglyMeasurable
      have h_lhs_i := h_rhs_i.mono' h_lhs_m
        (h_pw_comp.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
      refine ⟨h_lhs_i, ?_⟩
      have hle := integral_mono_ae h_lhs_i h_rhs_i h_pw_comp
      have hprod_eq : ∫ ω, ∫ s in Ioc (0 : ℝ≥0) T,
            ((E1 s ω) ^ 2 + (E2 s ω) ^ 2 + (E3 s ω) ^ 2) ∂timeMeasure ∂μ =
          (∫ z, (E1 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ)) +
          (∫ z, (E2 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ)) +
          (∫ z, (E3 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ)) := by
        have h12i := hE1_sq.add hE2_sq
        rw [show (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) T,
              ((E1 s ω) ^ 2 + (E2 s ω) ^ 2 + (E3 s ω) ^ 2) ∂timeMeasure) =
            fun ω ↦ ∫ s, ((E1 s ω) ^ 2 + (E2 s ω) ^ 2 + (E3 s ω) ^ 2) ∂(timeMeasureT T) from rfl,
          ← MeasureTheory.integral_prod_symm
              (fun z : ℝ≥0 × Ω ↦ (E1 z.1 z.2) ^ 2 + (E2 z.1 z.2) ^ 2 + (E3 z.1 z.2) ^ 2)
              (h12i.add hE3_sq)]
        rw [integral_add (f := fun z : ℝ≥0 × Ω ↦ (E1 z.1 z.2) ^ 2 + (E2 z.1 z.2) ^ 2) h12i hE3_sq,
          integral_add (f := fun z : ℝ≥0 × Ω ↦ (E1 z.1 z.2) ^ 2) hE1_sq hE2_sq]
      rw [integral_const_mul, hprod_eq] at hle
      have h1_val : ∫ z, (E1 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ) = (T : ℝ) * ε_u ^ 2 := by
        change ∫ _z : ℝ≥0 × Ω, ε_u ^ 2 ∂((timeMeasureT T).prod μ) = (T : ℝ) * ε_u ^ 2
        rw [integral_const, smul_eq_mul, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
          show timeMeasureT T Set.univ = ENNReal.ofReal (T : ℝ) by
            simp [timeMeasureT, MathFin.ItoIntegralL2.timeMeasure_Ioc],
          measure_univ, mul_one, ENNReal.toReal_ofReal hT_pos.le]
      have h2_lt : ∫ z, (E2 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ) < ε / (1000 * (T : ℝ)) :=
        (integral_mono hE2_sq htail_int hE2_sq_le).trans_lt htail_lt
      have h_t1 : (T : ℝ) * ((T : ℝ) * ε_u ^ 2) = ε / 1000 := by
        rw [Real.sq_sqrt (by positivity)]; field_simp [hT_pos.ne']
      have h_t2 : (T : ℝ) * ∫ z, (E2 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ) < ε / 1000 := by
        have := mul_lt_mul_of_pos_left h2_lt hT_pos
        field_simp [hT_pos.ne'] at this ⊢; linarith
      have h_t3 : (T : ℝ) * ∫ z, (E3 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ) < ε / 1000 := by
        have := mul_le_mul_of_nonneg_left hE3_int_le hT_pos.le
        have h_eq : (T : ℝ) * ((T : ℝ) * (LF : ℝ) ^ 2 * Cinc * (Δ : ℝ)) =
            (T : ℝ) ^ 2 * (LF : ℝ) ^ 2 * Cinc * (Δ : ℝ) := by ring
        linarith [h_inc_small, h_eq]
      have h_sum_lt : (T : ℝ) * ((T : ℝ) * ε_u ^ 2) +
          (T : ℝ) * ∫ z, (E2 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ) +
          (T : ℝ) * ∫ z, (E3 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ) < 3 * (ε / 1000) := by
        linarith [h_t1, h_t2, h_t3]
      calc 6 * ∫ ω, ‖∫ s in Ioc (0 : ℝ≥0) t_comp, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2 ∂μ
          ≤ 6 * (12 * (T : ℝ) * ((∫ z, (E1 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ)) +
              (∫ z, (E2 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ)) +
              (∫ z, (E3 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ)))) := by linarith [hle]
        _ = 72 * ((T : ℝ) * ((T : ℝ) * ε_u ^ 2) +
              (T : ℝ) * ∫ z, (E2 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ) +
              (T : ℝ) * ∫ z, (E3 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ)) := by rw [h1_val]; ring
        _ < 216 * (ε / 1000) := by linarith [h_sum_lt]
    -- Partial cell `Ioc t_comp t` (length `≤ Δ`)
    have hA_part : Integrable (fun ω ↦
          ‖∫ s in Ioc t_comp t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2) μ ∧
        6 * ∫ ω, ‖∫ s in Ioc t_comp t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2 ∂μ <
          48 * (ε / 1000) := by
      have hsub_pt : Ioc t_comp t ⊆ Ioc 0 T := fun s hs ↦
        ⟨lt_of_le_of_lt zero_le hs.1, hs.2.trans ht⟩
      have h_sq_12 := hφ_sub_int hφ1_pred hφ2_pred
        (fun s hs ω ↦ (hφ_bd hs ω).1) (fun s hs ω ↦ (hφ_bd hs ω).2.1)
      have h_pt_cs : ∀ᵐ ω ∂μ,
          ‖∫ s in Ioc t_comp t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2 ≤
            (Δ : ℝ) * ∫ s in Ioc t_comp t, ‖φ₁ s ω - φ₂ s ω‖ ^ 2 ∂timeMeasure := by
        filter_upwards [h_sq_12.prod_left_ae] with ω hω_sq
        have hlp : MemLp (fun s ↦ ‖φ₁ s ω - φ₂ s ω‖) 2 (timeMeasure.restrict (Ioc t_comp t)) :=
          ((memLp_two_iff_integrable_sq
            (((hφ1_pred.sub hφ2_pred).mono ℱ.predictable_le_prod).comp_measurable
              measurable_prodMk_right).norm.aestronglyMeasurable).mpr
            (hω_sq.congr (ae_of_all _ fun _ ↦ by simp))).mono_measure
            (Measure.restrict_mono hsub_pt le_rfl)
        have : IsFiniteMeasure (timeMeasure.restrict (Ioc t_comp t)) :=
          ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
        have hcs := MathFin.sq_integral_le_measureReal_mul hlp
        have hvol :
            (timeMeasure.restrict (Ioc t_comp t)).real Set.univ = (t : ℝ) - (t_comp : ℝ) := by
          rw [Measure.real, Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast ht_comp_le))]
        rw [← Measure.real, hvol] at hcs
        calc ‖∫ s in Ioc t_comp t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2
            ≤ (∫ s in Ioc t_comp t, ‖φ₁ s ω - φ₂ s ω‖ ∂timeMeasure) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2
          _ ≤ ((t : ℝ) - (t_comp : ℝ)) * ∫ s in Ioc t_comp t, ‖φ₁ s ω - φ₂ s ω‖ ^ 2 ∂timeMeasure :=
              hcs
          _ ≤ (Δ : ℝ) * ∫ s in Ioc t_comp t, ‖φ₁ s ω - φ₂ s ω‖ ^ 2 ∂timeMeasure :=
              mul_le_mul_of_nonneg_right ht_sub_le_Δ (integral_nonneg fun _ ↦ sq_nonneg _)
      have h_sub_sq : Integrable (fun z : ℝ≥0 × Ω ↦ ‖φ₁ z.1 z.2 - φ₂ z.1 z.2‖ ^ 2)
          ((timeMeasure.restrict (Ioc t_comp t)).prod μ) :=
        h_sq_12.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_pt le_rfl) le_rfl)
      have h_rhs_i : Integrable (fun ω ↦
          (Δ : ℝ) * ∫ s in Ioc t_comp t, ‖φ₁ s ω - φ₂ s ω‖ ^ 2 ∂timeMeasure) μ :=
        h_sub_sq.integral_prod_right.const_mul (Δ : ℝ)
      have h_lhs_i := h_rhs_i.mono'
        (((continuous_norm.pow 2).comp_stronglyMeasurable
          (((hφ1_pred.sub hφ2_pred).mono ℱ.predictable_le_prod).integral_prod_left))
          |>.aestronglyMeasurable)
        (h_pt_cs.mono fun ω hω ↦ by
          change ‖‖∫ s in Ioc t_comp t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2‖ ≤ _
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
      refine ⟨h_lhs_i, ?_⟩
      have hle := integral_mono_ae h_lhs_i h_rhs_i h_pt_cs
      have h_eq_prod : ∫ ω, ∫ s in Ioc t_comp t, ‖φ₁ s ω - φ₂ s ω‖ ^ 2 ∂timeMeasure ∂μ =
          ∫ s in Ioc t_comp t, ∫ ω, ‖φ₁ s ω - φ₂ s ω‖ ^ 2 ∂μ ∂timeMeasure := by
        rw [← MeasureTheory.integral_prod_symm
              (fun z : ℝ≥0 × Ω ↦ ‖φ₁ z.1 z.2 - φ₂ z.1 z.2‖ ^ 2) h_sub_sq,
            MeasureTheory.integral_prod _ h_sub_sq]
      rw [integral_const_mul, h_eq_prod] at hle
      have h_in_le : ∫ s in Ioc t_comp t, ∫ ω, ‖φ₁ s ω - φ₂ s ω‖ ^ 2 ∂μ ∂timeMeasure ≤
          (Δ : ℝ) * (8 * (MF ^ 2 + (LF : ℝ) ^ 2 * MX)) := by
        calc ∫ s in Ioc t_comp t, ∫ ω, ‖φ₁ s ω - φ₂ s ω‖ ^ 2 ∂μ ∂timeMeasure
            ≤ ∫ _s in Ioc t_comp t, (8 * (MF ^ 2 + (LF : ℝ) ^ 2 * MX)) ∂timeMeasure := by
              have : IsFiniteMeasure (timeMeasure.restrict (Ioc t_comp t)) :=
                ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
              refine integral_mono_ae h_sub_sq.integral_prod_left (integrable_const _) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc,
                h_sub_sq.prod_right_ae] with s hs hi
              calc ∫ ω, ‖φ₁ s ω - φ₂ s ω‖ ^ 2 ∂μ
                  ≤ ∫ ω, (8 * MF ^ 2 + 8 * (LF : ℝ) ^ 2 * ‖Xκ s ω‖ ^ 2) ∂μ :=
                    integral_mono hi
                      ((integrable_const _).add
                        ((hX_mem s (hsub_pt hs).2).norm.integrable_sq.const_mul _))
                      fun ω ↦ by
                        have := h_bd_12 s (hsub_pt hs) ω
                        nlinarith [sq_nonneg (MF - (LF : ℝ) * ‖Xκ s ω‖),
                          norm_nonneg (φ₁ s ω - φ₂ s ω)]
                _ = 8 * MF ^ 2 + 8 * (LF : ℝ) ^ 2 * ∫ ω, ‖Xκ s ω‖ ^ 2 ∂μ := by
                    rw [integral_add (integrable_const _)
                      ((hX_mem s (hsub_pt hs).2).norm.integrable_sq.const_mul _),
                      integral_const, probReal_univ, one_smul, integral_const_mul]
                _ ≤ 8 * (MF ^ 2 + (LF : ℝ) ^ 2 * MX) := by
                    nlinarith [hX_mom s (hsub_pt hs).2]
          _ = ((t : ℝ) - (t_comp : ℝ)) * (8 * (MF ^ 2 + (LF : ℝ) ^ 2 * MX)) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real,
                MathFin.ItoIntegralL2.timeMeasure_Ioc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr (by exact_mod_cast ht_comp_le))]
          _ ≤ (Δ : ℝ) * (8 * (MF ^ 2 + (LF : ℝ) ^ 2 * MX)) :=
              mul_le_mul_of_nonneg_right ht_sub_le_Δ (by positivity)
      have hΔ2_le : (Δ : ℝ) * (Δ : ℝ) ≤ (T : ℝ) * (Δ : ℝ) :=
        mul_le_mul_of_nonneg_right hΔ_le_T hΔ_pos.le
      change ∫ ω, ‖∫ s in Ioc t_comp t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2 ∂μ ≤ _ at hle
      calc 6 * ∫ ω, ‖∫ s in Ioc t_comp t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2 ∂μ
          ≤ 6 * ((Δ : ℝ) * ((Δ : ℝ) * (8 * (MF ^ 2 + (LF : ℝ) ^ 2 * MX)))) := by
            nlinarith [hle, h_in_le, hΔ_pos]
        _ = 48 * ((MF ^ 2 + (LF : ℝ) ^ 2 * MX) * ((Δ : ℝ) * (Δ : ℝ))) := by ring
        _ ≤ 48 * ((MF ^ 2 + (LF : ℝ) ^ 2 * MX) * ((T : ℝ) * (Δ : ℝ))) := by
            gcongr
        _ = 48 * ((MF ^ 2 + (LF : ℝ) ^ 2 * MX) * (T : ℝ) * (Δ : ℝ)) := by ring
        _ < 48 * (ε / 1000) := by linarith [h_part_small]
    -- Final 3-term assembly: `3 * (2 A_comp + 2 A_part + B + C) < 279 / 1000 * ε < ε`
    have h_ae_final : ∀ᵐ ω ∂μ,
        ‖∫ s in Ioc (0 : ℝ≥0) t, (φ₁ s ω - φ₄ s ω) ∂timeMeasure‖ ^ 2 ≤
          6 * ‖∫ s in Ioc (0 : ℝ≥0) t_comp, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2 +
          6 * ‖∫ s in Ioc t_comp t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2 +
          3 * ‖∫ s in Ioc (0 : ℝ≥0) t, (φ₂ s ω - φ₃ s ω) ∂timeMeasure‖ ^ 2 +
          3 * ‖∫ s in Ioc (0 : ℝ≥0) t, (φ₃ s ω - φ₄ s ω) ∂timeMeasure‖ ^ 2 := by
      filter_upwards [h_ae_int (hφ1_pred.sub hφ2_pred) h_bd_12,
        h_ae_int (hφ2_pred.sub hφ3_pred) h_bd_23,
        h_ae_int (hφ3_pred.sub hφ4_pred) h_bd_34] with ω h12 h23 h34
      have hsplit : ∫ s in Ioc (0 : ℝ≥0) t, (φ₁ s ω - φ₄ s ω) ∂timeMeasure =
          (∫ s in Ioc (0 : ℝ≥0) t_comp, (φ₁ s ω - φ₂ s ω) ∂timeMeasure) +
          (∫ s in Ioc t_comp t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure) +
          (∫ s in Ioc (0 : ℝ≥0) t, (φ₂ s ω - φ₃ s ω) ∂timeMeasure) +
          (∫ s in Ioc (0 : ℝ≥0) t, (φ₃ s ω - φ₄ s ω) ∂timeMeasure) := by
        have h_tel : (fun s ↦ φ₁ s ω - φ₄ s ω) =
            fun s ↦ ((φ₁ s ω - φ₂ s ω) + (φ₂ s ω - φ₃ s ω)) + (φ₃ s ω - φ₄ s ω) := by
          ext s; abel
        have h12_t : Integrable (fun s ↦ φ₁ s ω - φ₂ s ω) (timeMeasure.restrict (Ioc 0 t)) :=
          h12.mono_set (Ioc_subset_Ioc_right ht)
        have h23_t : Integrable (fun s ↦ φ₂ s ω - φ₃ s ω) (timeMeasure.restrict (Ioc 0 t)) :=
          h23.mono_set (Ioc_subset_Ioc_right ht)
        have h34_t : Integrable (fun s ↦ φ₃ s ω - φ₄ s ω) (timeMeasure.restrict (Ioc 0 t)) :=
          h34.mono_set (Ioc_subset_Ioc_right ht)
        rw [h_tel, integral_add (f := fun s ↦ (φ₁ s ω - φ₂ s ω) + (φ₂ s ω - φ₃ s ω))
          (h12_t.add h23_t) h34_t, integral_add h12_t h23_t]
        have h_union : Ioc (0 : ℝ≥0) t_comp ∪ Ioc t_comp t = Ioc (0 : ℝ≥0) t :=
          Set.Ioc_union_Ioc_eq_Ioc bot_le ht_comp_le
        have h_disj : Disjoint (Ioc (0 : ℝ≥0) t_comp) (Ioc t_comp t) :=
          Set.Ioc_disjoint_Ioc_of_le le_rfl
        have h_sp : ∫ s in Ioc (0 : ℝ≥0) t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure =
            (∫ s in Ioc (0 : ℝ≥0) t_comp, (φ₁ s ω - φ₂ s ω) ∂timeMeasure) +
            (∫ s in Ioc t_comp t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure) := by
          rw [← h_union, setIntegral_union (f := fun s ↦ φ₁ s ω - φ₂ s ω) h_disj measurableSet_Ioc
            (h12.mono_set (Ioc_subset_Ioc_right ht_comp_le_T))
            (h12.mono_set (fun s hs ↦ ⟨lt_of_le_of_lt zero_le hs.1, hs.2.trans ht⟩))]
        rw [h_sp]
      rw [hsplit]
      have hn := norm_add_le
        ((∫ s in Ioc (0 : ℝ≥0) t_comp, (φ₁ s ω - φ₂ s ω) ∂timeMeasure) +
         (∫ s in Ioc t_comp t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure))
        ((∫ s in Ioc (0 : ℝ≥0) t, (φ₂ s ω - φ₃ s ω) ∂timeMeasure) +
         (∫ s in Ioc (0 : ℝ≥0) t, (φ₃ s ω - φ₄ s ω) ∂timeMeasure))
      have hn1 := norm_add_le
        (∫ s in Ioc (0 : ℝ≥0) t_comp, (φ₁ s ω - φ₂ s ω) ∂timeMeasure)
        (∫ s in Ioc t_comp t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure)
      have hn2 := norm_add_le
        (∫ s in Ioc (0 : ℝ≥0) t, (φ₂ s ω - φ₃ s ω) ∂timeMeasure)
        (∫ s in Ioc (0 : ℝ≥0) t, (φ₃ s ω - φ₄ s ω) ∂timeMeasure)
      have h_sq_4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
          {x : ℝ} (hx : 0 ≤ x) (h : x ≤ (a + b) + (c + d)) :
          x ^ 2 ≤ 6 * a ^ 2 + 6 * b ^ 2 + 3 * c ^ 2 + 3 * d ^ 2 := by
        have h1 : x ^ 2 ≤ ((a + b) + (c + d)) ^ 2 := pow_le_pow_left₀ hx h 2
        have h2 := sq_nonneg (2 * (a + b) - (c + d))
        have h3 := sq_nonneg (a - b)
        have h4 := sq_nonneg (c - d)
        linarith [show ((a + b) + (c + d)) ^ 2 ≤ 3 * (a + b) ^ 2 + (3 / 2) * (c + d) ^ 2 by
            linarith,
          show (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) by linarith,
          show (c + d) ^ 2 ≤ 2 * (c ^ 2 + d ^ 2) by linarith]
      have htot : ‖((∫ s in Ioc (0 : ℝ≥0) t_comp, (φ₁ s ω - φ₂ s ω) ∂timeMeasure) +
          (∫ s in Ioc t_comp t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure)) +
          ((∫ s in Ioc (0 : ℝ≥0) t, (φ₂ s ω - φ₃ s ω) ∂timeMeasure) +
          (∫ s in Ioc (0 : ℝ≥0) t, (φ₃ s ω - φ₄ s ω) ∂timeMeasure))‖ ≤
          (‖∫ s in Ioc (0 : ℝ≥0) t_comp, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ +
          ‖∫ s in Ioc t_comp t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖) +
          (‖∫ s in Ioc (0 : ℝ≥0) t, (φ₂ s ω - φ₃ s ω) ∂timeMeasure‖ +
          ‖∫ s in Ioc (0 : ℝ≥0) t, (φ₃ s ω - φ₄ s ω) ∂timeMeasure‖) :=
        add_le_add hn1 hn2 |> hn.trans
      have hres := h_sq_4 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _) htot
      rw [← add_assoc] at hres
      exact hres
    have h_sum_rhs := (((hA_comp.1.const_mul 6).add (hA_part.1.const_mul 6)).add
      (hB.1.const_mul 3)).add (hC.1.const_mul 3)
    have h_lhs_m : AEStronglyMeasurable (fun ω ↦
        ‖∫ s in Ioc (0 : ℝ≥0) t, (φ₁ s ω - φ₄ s ω) ∂timeMeasure‖ ^ 2) μ := h_lhs_m_14 t
    have h_lhs_i := h_sum_rhs.mono' h_lhs_m
      (h_ae_final.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
    have h_int_le :
        ∫ ω, ‖∫ s in Ioc (0 : ℝ≥0) t, (φ₁ s ω - φ₄ s ω) ∂timeMeasure‖ ^ 2 ∂μ ≤
          6 * (∫ ω, ‖∫ s in Ioc (0 : ℝ≥0) t_comp, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2 ∂μ) +
          6 * (∫ ω, ‖∫ s in Ioc t_comp t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2 ∂μ) +
          3 * (∫ ω, ‖∫ s in Ioc (0 : ℝ≥0) t, (φ₂ s ω - φ₃ s ω) ∂timeMeasure‖ ^ 2 ∂μ) +
          3 * (∫ ω, ‖∫ s in Ioc (0 : ℝ≥0) t, (φ₃ s ω - φ₄ s ω) ∂timeMeasure‖ ^ 2 ∂μ) := by
      have hi1 : Integrable (fun ω ↦
          6 * ‖∫ s in Ioc (0 : ℝ≥0) t_comp, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2) μ :=
        hA_comp.1.const_mul 6
      have hi2 : Integrable (fun ω ↦
          6 * ‖∫ s in Ioc t_comp t, (φ₁ s ω - φ₂ s ω) ∂timeMeasure‖ ^ 2) μ :=
        hA_part.1.const_mul 6
      have hi3 : Integrable (fun ω ↦
          3 * ‖∫ s in Ioc (0 : ℝ≥0) t, (φ₂ s ω - φ₃ s ω) ∂timeMeasure‖ ^ 2) μ :=
        hB.1.const_mul 3
      have hi4 : Integrable (fun ω ↦
          3 * ‖∫ s in Ioc (0 : ℝ≥0) t, (φ₃ s ω - φ₄ s ω) ∂timeMeasure‖ ^ 2) μ :=
        hC.1.const_mul 3
      refine (integral_mono_ae h_lhs_i h_sum_rhs h_ae_final).trans_eq ?_
      have e1 := integral_add ((hi1.add hi2).add hi3) hi4
      have e2 := integral_add (hi1.add hi2) hi3
      have e3 := integral_add hi1 hi2
      simp only [Pi.add_apply] at e1 e2 e3 ⊢
      rw [e1, e2, e3, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul]
    linarith [h_int_le, hA_comp.2, hA_part.2, hB.2, hC.2]
end ChatteringAvg

end OptimizationDynamics.OptimalControl.Stochastic
