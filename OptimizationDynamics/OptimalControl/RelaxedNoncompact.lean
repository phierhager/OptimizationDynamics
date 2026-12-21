/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.OptimalControl.FilippovCesariAdvanced
public import OptimizationDynamics.OptimalControl.Relaxed
import OptimizationDynamics.OptimalControl.RelaxedAdvanced

/-! # Noncompact relaxed controls and ordinary approximation (`13.13`)

Extends `OptimizationDynamics.OptimalControl.RelaxedAdvanced` to unbounded closed control sets
`U_set : Set V` ([warga1972]):
1. `IsNoncompactRelaxedAdmissible`: Young-measure relaxed admissible pairs on a possibly unbounded
   closed control set with integrable first control moment `∫_a^b ∫ ‖u‖ dν(t) dt < ∞`.
2. `exists_noncompact_ordinary_approx_of_relaxed`: truncates `ν` to compact balls
   `U_set ∩ closedBall 0 R`, controls trajectory and Bolza-cost error via dominated convergence
   and Grönwall's inequality, and applies compact relaxation density inside open state and
   terminal constraints.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl

section NoncompactRelaxed

private lemma measurable_lintegral_of_measurable_measure {V : Type*} [MeasurableSpace V]
    {μ : ℝ → Measure V} (hμ : Measurable μ) {φ : V → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable fun t ↦ ∫⁻ u, φ u ∂μ t := by
  have hsimple : ∀ s : SimpleFunc V ℝ≥0∞, Measurable fun t ↦ ∫⁻ u, s u ∂μ t := fun s ↦ by
    have heq : (fun t ↦ ∫⁻ u, s u ∂μ t) =
        fun t ↦ ∑ c ∈ s.range, c * μ t (s ⁻¹' {c}) := by
      ext t; rw [SimpleFunc.lintegral_eq_lintegral]; rfl
    rw [heq]
    exact Finset.measurable_sum _ fun c _ ↦
      measurable_const.mul ((Measure.measurable_coe (s.measurableSet_fiber c)).comp hμ)
  have heq : (fun t ↦ ∫⁻ u, φ u ∂μ t) =
      fun t ↦ ⨆ m, ∫⁻ u, (SimpleFunc.eapprox φ m) u ∂μ t := by
    ext t
    rw [← lintegral_iSup (fun m ↦ (SimpleFunc.eapprox φ m).measurable)
      (fun _ _ h ↦ SimpleFunc.monotone_eapprox φ h)]
    congr 1; ext u; exact (SimpleFunc.iSup_eapprox_apply hφ u).symm
  rw [heq]
  exact Measurable.iSup fun m ↦ hsimple (SimpleFunc.eapprox φ m)

private lemma measurable_integral_real_of_measurable_measure {V : Type*} [MeasurableSpace V]
    {μ : ℝ → Measure V} (hμ : Measurable μ) {φ : V → ℝ} (hφ : Measurable φ) :
    Measurable fun t ↦ @ite ℝ (Integrable φ (μ t)) (Classical.propDecidable _)
      (∫ u, φ u ∂μ t) 0 := by
  classical
  have hpos : Measurable fun t ↦ (∫⁻ u, ENNReal.ofReal (φ u) ∂μ t).toReal :=
    (measurable_lintegral_of_measurable_measure hμ hφ.ennreal_ofReal).ennreal_toReal
  have hneg : Measurable fun t ↦ (∫⁻ u, ENNReal.ofReal (-φ u) ∂μ t).toReal :=
    (measurable_lintegral_of_measurable_measure hμ hφ.neg.ennreal_ofReal).ennreal_toReal
  have h_mset : MeasurableSet {t : ℝ | Integrable φ (μ t)} := by
    have heq : {t : ℝ | Integrable φ (μ t)} =
        {t : ℝ | (∫⁻ u, ‖φ u‖ₑ ∂μ t) < ∞} := by
      ext t; simp [Integrable, HasFiniteIntegral, hφ.aestronglyMeasurable]
    rw [heq]
    exact measurableSet_lt (measurable_lintegral_of_measurable_measure hμ hφ.enorm) measurable_const
  have h_eq : (fun t ↦ if Integrable φ (μ t) then ∫ u, φ u ∂μ t else 0) =
      {t : ℝ | Integrable φ (μ t)}.indicator
        (fun t ↦ (∫⁻ u, ENNReal.ofReal (φ u) ∂μ t).toReal -
          (∫⁻ u, ENNReal.ofReal (-φ u) ∂μ t).toReal) := by
    ext t; by_cases ht : Integrable φ (μ t)
    · simp only [ht, ↓reduceIte, Set.mem_ofPred_eq, indicator_of_mem]
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part ht
    · simp [ht]
  rw [h_eq]
  exact (hpos.sub hneg).indicator h_mset

private lemma aestronglyMeasurable_integral_real_of_continuous {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {a b : ℝ} (hab : a < b)
    {μ : ℝ → Measure V} (hμ : Measurable μ)
    (hμ_prob : ∀ t, IsProbabilityMeasure (μ t))
    {h : ℝ → V → ℝ} (hh : Continuous h.uncurry)
    (h_int : ∀ t ∈ Icc a b, Integrable (h t) (μ t)) :
    AEStronglyMeasurable (fun t ↦ ∫ u, h t u ∂μ t) (volume.restrict (Icc a b)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  classical
  have h_ball_meas : ∀ m : ℕ,
      AEStronglyMeasurable (fun t ↦ ∫ u in closedBall (0 : V) m, h t u ∂μ t)
        (volume.restrict (Icc a b)) := by
    intro m
    let K : Set V := closedBall 0 m
    have hK_cpt : IsCompact K := isCompact_closedBall 0 m
    have hK_meas : MeasurableSet K := measurableSet_closedBall
    have h_unif := ((isCompact_Icc (a := a) (b := b)).prod hK_cpt).uniformContinuousOn_of_continuous
      hh.continuousOn
    let idx : ℕ → ℝ → ℕ := fun N t ↦
      min (⌊((N : ℝ) + 1) * (t - a) / (b - a)⌋.toNat) N
    let tGrid : ℕ → ℕ → ℝ := fun N j ↦ a + (j : ℝ) / ((N : ℝ) + 1) * (b - a)
    let g_apx : ℕ → ℝ → ℝ := fun N t ↦
      ∑ j ∈ Finset.range (N + 1),
        ({s : ℝ | idx N s = j}).indicator
          (fun s ↦ ∫ u, K.indicator (h (tGrid N j)) u ∂μ s) t
    have h_idx_meas : ∀ N, Measurable (idx N) := fun N ↦
      ((measurable_of_countable Int.toNat).comp
        ((Monotone.measurable (fun _ _ h ↦ Int.floor_mono h)).comp
          (((measurable_id.sub measurable_const).const_mul _).div_const _))).min measurable_const
    have h_apx_meas : ∀ N, Measurable (g_apx N) := fun N ↦ by
      refine Finset.measurable_sum _ fun j _ ↦ ?_
      have h_ms : MeasurableSet {s : ℝ | idx N s = j} :=
        (h_idx_meas N) (measurableSet_singleton j)
      have hφ_m : Measurable (K.indicator (h (tGrid N j))) :=
        (hh.comp (continuous_const.prodMk continuous_id)).measurable.indicator hK_meas
      have hφ_int : ∀ s, Integrable (K.indicator (h (tGrid N j))) (μ s) := fun s ↦ by
        obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn
          (hh.comp (continuous_const.prodMk continuous_id)).continuousOn
        have := hμ_prob s
        exact (integrable_const M).mono' hφ_m.aestronglyMeasurable
          (Eventually.of_forall fun u ↦ by
            by_cases hu : u ∈ K
            · simpa [hu] using hM u hu
            · simp only [indicator_of_notMem hu, norm_zero]
              by_cases hne : K.Nonempty
              · obtain ⟨u₀, hu₀⟩ := hne; exact (norm_nonneg _).trans (hM u₀ hu₀)
              · exact (hne ⟨0, mem_closedBall_self (Nat.cast_nonneg m)⟩).elim)
      have h_eq_if : (fun s ↦ ∫ u, K.indicator (h (tGrid N j)) u ∂μ s) =
          fun s ↦ if Integrable (K.indicator (h (tGrid N j))) (μ s) then
            ∫ u, K.indicator (h (tGrid N j)) u ∂μ s else 0 := by
        ext s; simp only [hφ_int s, ↓reduceIte]
      refine Measurable.indicator ?_ h_ms
      rw [h_eq_if]
      exact measurable_integral_real_of_measurable_measure hμ hφ_m
    have h_apx_tend : ∀ t ∈ Icc a b,
        Tendsto (fun N ↦ g_apx N t) atTop (𝓝 (∫ u in K, h t u ∂μ t)) := by
      intro t ht
      have hg_val : ∀ N, g_apx N t = ∫ u in K, h (tGrid N (idx N t)) u ∂μ t := by
        intro N
        have hj_mem : idx N t ∈ Finset.range (N + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))
        simp only [g_apx, Finset.sum_indicator_eq_sum_filter, Set.mem_ofPred_eq]
        rw [Finset.sum_eq_single (idx N t)]
        · simp [integral_indicator hK_meas]
        · intro j hj hne
          exact (hne (Finset.mem_filter.mp hj).2.symm).elim
        · intro hnot
          exact (hnot (Finset.mem_filter.mpr ⟨hj_mem, rfl⟩)).elim
      have htG_mem : ∀ N, tGrid N (idx N t) ∈ Icc a b := fun N ↦ by
        have hleN : (idx N t : ℝ) ≤ (N : ℝ) + 1 := by
          have : idx N t ≤ N := min_le_right _ _
          exact_mod_cast this.trans (Nat.le_succ N)
        refine ⟨by
          dsimp [tGrid]
          have hnn : 0 ≤ (idx N t : ℝ) / ((N : ℝ) + 1) :=
            div_nonneg (Nat.cast_nonneg _) (by positivity)
          nlinarith, ?_⟩
        dsimp [tGrid]
        have : (idx N t : ℝ) / ((N : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr hleN
        nlinarith
      have htG_dist : ∀ N, |t - tGrid N (idx N t)| ≤ (b - a) / ((N : ℝ) + 1) := fun N ↦ by
        let y : ℝ := ((N : ℝ) + 1) * (t - a) / (b - a)
        have hy_nn : 0 ≤ y := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht.1)) hba.le
        have hy_le : y ≤ (N : ℝ) + 1 := by
          dsimp [y]; rw [div_le_iff₀ hba]; nlinarith [ht.2]
        have h_idx_diff : |y - (idx N t : ℝ)| ≤ 1 := by
          by_cases hfl : ⌊y⌋.toNat ≤ N
          · have hidx : idx N t = ⌊y⌋.toNat := min_eq_left hfl
            have hcast : (idx N t : ℝ) = (⌊y⌋ : ℝ) := by
              rw [hidx]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hy_nn)
            rw [hcast, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le y))]
            linarith [Int.lt_floor_add_one y]
          · have hidx : idx N t = N := min_eq_right (le_of_not_ge hfl)
            have hge : (N : ℝ) + 1 ≤ y := by
              have h1 : N + 1 ≤ ⌊y⌋.toNat := Nat.succ_le_of_lt (lt_of_not_ge hfl)
              have h2 : ((N + 1 : ℕ) : ℝ) ≤ (⌊y⌋ : ℝ) := by
                have := (Nat.cast_le (α := ℝ)).mpr h1
                have hc : (⌊y⌋.toNat : ℝ) = (⌊y⌋ : ℝ) := by
                  exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hy_nn)
                linarith
              push_cast at h2; linarith [Int.floor_le y]
            rw [hidx, abs_of_nonneg (by linarith)]; linarith
        have h_val : t - tGrid N (idx N t) = (y - (idx N t : ℝ)) / ((N : ℝ) + 1) * (b - a) := by
          dsimp [tGrid, y]; field_simp; ring
        rw [h_val, abs_mul, abs_div, abs_of_pos hba,
          abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
        calc |y - (idx N t : ℝ)| / ((N : ℝ) + 1) * (b - a)
            ≤ 1 / ((N : ℝ) + 1) * (b - a) := by gcongr
          _ = (b - a) / ((N : ℝ) + 1) := by ring
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp h_unif (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [hg_val n, Real.dist_eq]
      have h_dist_lt : |t - tGrid n (idx n t)| < δ := by
        calc |t - tGrid n (idx n t)|
            ≤ (b - a) / ((n : ℝ) + 1) := htG_dist n
          _ < (b - a) / ((b - a) / δ) := by
              gcongr
              have : (N : ℝ) ≤ n := by exact_mod_cast hn
              linarith
          _ = δ := by field_simp
      have := hμ_prob t
      have h_i1 : IntegrableOn (h (tGrid n (idx n t))) K (μ t) := by
        obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn
          (hh.comp (continuous_const.prodMk continuous_id)).continuousOn
        exact (integrable_const M).mono'
          (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          ((ae_restrict_mem hK_meas).mono fun u hu ↦ hM u hu)
      have h_i2 : IntegrableOn (h t) K (μ t) := (h_int t ht).integrableOn
      rw [← integral_sub h_i1 h_i2]
      calc |∫ u in K, (h (tGrid n (idx n t)) u - h t u) ∂μ t|
          ≤ ∫ u in K, |h (tGrid n (idx n t)) u - h t u| ∂μ t := abs_integral_le_integral_abs
        _ ≤ ∫ _u in K, ε / 2 ∂μ t := by
            refine setIntegral_mono_on (h_i1.sub h_i2).abs
              (integrable_const (ε / 2)).integrableOn hK_meas fun u hu ↦ ?_
            have := hδ (tGrid n (idx n t), u) ⟨htG_mem n, hu⟩ (t, u) ⟨ht, hu⟩
              (by rw [Prod.dist_eq, dist_self, max_lt_iff]
                  exact ⟨by rw [Real.dist_eq, abs_sub_comm]; exact h_dist_lt, hδ_pos⟩)
            exact (Real.dist_eq _ _ ▸ this).le
        _ ≤ ε / 2 := by
            have hle1 : (μ t).real K ≤ 1 := by
              have : (μ t) K ≤ 1 := (measure_mono (subset_univ K)).trans_eq measure_univ
              exact (ENNReal.toReal_mono ENNReal.one_ne_top this).trans_eq ENNReal.toReal_one
            simp only [setIntegral_const, smul_eq_mul]; nlinarith
        _ < ε := half_lt_self hε
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ (h_apx_meas N).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall h_apx_tend))
  have h_tend : ∀ t ∈ Icc a b,
      Tendsto (fun m : ℕ ↦ ∫ u in closedBall (0 : V) m, h t u ∂μ t) atTop
        (𝓝 (∫ u, h t u ∂μ t)) := by
    intro t ht
    have h_ind : ∀ m : ℕ, ∫ u in closedBall (0 : V) m, h t u ∂μ t =
        ∫ u, (closedBall (0 : V) m).indicator (h t) u ∂μ t := fun m ↦
      (integral_indicator measurableSet_closedBall).symm
    simp_rw [h_ind]
    refine tendsto_integral_of_dominated_convergence (fun u ↦ |h t u|)
      (fun m ↦ (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.indicator
        measurableSet_closedBall)
      (h_int t ht).abs
      (fun m ↦ Eventually.of_forall fun u ↦ by
        by_cases hu : u ∈ closedBall (0 : V) m <;> simp [hu])
      (Eventually.of_forall fun u ↦ by
        obtain ⟨M, hM⟩ := exists_nat_ge ‖u‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop M] with m hm
        have hu : u ∈ closedBall (0 : V) m := by
          rw [mem_closedBall, dist_zero_right]
          exact hM.trans (by exact_mod_cast hm)
        simp [hu])
  exact aestronglyMeasurable_of_tendsto_ae atTop h_ball_meas
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall h_tend))

private lemma aestronglyMeasurable_integral_of_continuous {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {a b : ℝ} (hab : a < b)
    {μ : ℝ → Measure V} (hμ : Measurable μ)
    (hμ_prob : ∀ t, IsProbabilityMeasure (μ t))
    {h : ℝ → V → Y} (hh : Continuous h.uncurry)
    (h_int : ∀ t ∈ Icc a b, Integrable (h t) (μ t)) :
    AEStronglyMeasurable (fun t ↦ ∫ u, h t u ∂μ t) (volume.restrict (Icc a b)) := by
  let bY := stdOrthonormalBasis ℝ Y
  have h_eq : ∀ t ∈ Icc a b,
      (∑ i, (∫ u, ⟪bY i, h t u⟫ ∂μ t) • bY i) = ∫ u, h t u ∂μ t := by
    intro t ht
    rw [← bY.sum_repr' (∫ u, h t u ∂μ t)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    exact (innerSL ℝ (bY i)).integral_comp_comm (h_int t ht)
  have hsum : AEStronglyMeasurable
      (fun t ↦ ∑ i : Fin (Module.finrank ℝ Y), (∫ u, ⟪bY i, h t u⟫ ∂μ t) • bY i)
      (volume.restrict (Icc a b)) := by
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    refine (aestronglyMeasurable_integral_real_of_continuous hab hμ hμ_prob ?_ ?_).smul_const
      (bY i)
    · exact continuous_const.inner hh
    · exact fun t ht ↦ (innerSL ℝ (bY i)).integrable_comp (h_int t ht)
  exact hsum.congr ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall h_eq))

private lemma integrable_of_linear_growth {E V Y : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V]
    [NormedAddCommGroup Y]
    {a b : ℝ} {C : ℝ} {μ : Measure V} [IsProbabilityMeasure μ]
    {g : ℝ → E → V → Y} (hg_c : Continuous (fun p : (ℝ × E) × V ↦ g p.1.1 p.1.2 p.2))
    (hg_bd : ∀ t ∈ Icc a b, ∀ z u, ‖g t z u‖ ≤ C * (1 + ‖z‖ + ‖u‖))
    {t : ℝ} (ht : t ∈ Icc a b) (z : E) (h_iu : Integrable (fun u : V ↦ ‖u‖) μ) :
    Integrable (fun u ↦ g t z u) μ := by
  refine (((integrable_const (1 + ‖z‖)).add h_iu).const_mul C).mono'
    (hg_c.comp ((continuous_const (y := (t, z))).prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ (hg_bd t ht z u).trans ?_)
  dsimp only [Pi.add_apply]; linarith

private lemma tendsto_l1_trunc_measure {E V Y : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b C Rx : ℝ} (hC : 0 ≤ C) (hRx_nn : 0 ≤ Rx) {U_set : Set V} {u₀ : V}
    {Uball : ℕ → Set V} (hUb_meas : ∀ n, MeasurableSet (Uball n))
    (hUb_mono : ∀ {n₁ n₂}, n₁ ≤ n₂ → Uball n₁ ⊆ Uball n₂)
    (hUb_iUnion : (⋃ n : ℕ, Uball n) = U_set)
    {ν : ℝ → ProbabilityMeasure V} {μ_n : ℕ → ℝ → ProbabilityMeasure V}
    (h_supp_ae : ∀ᵐ t ∂volume.restrict (Icc a b), (ν t : Measure V) U_setᶜ = 0)
    (h_iu_ν : ∀ t ∈ Icc a b, Integrable (fun u : V ↦ ‖u‖) (ν t : Measure V))
    (h_iu_μ : ∀ n, ∀ t ∈ Icc a b, Integrable (fun u : V ↦ ‖u‖) (μ_n n t : Measure V))
    (hμ_eq : ∀ n t, (2⁻¹ : ℝ≥0∞) ≤ (ν t : Measure V) (Uball n) →
      (μ_n n t : Measure V) =
        ((ν t : Measure V) (Uball n))⁻¹ • (ν t : Measure V).restrict (Uball n))
    {x : ℝ → E} (hRx : ∀ t ∈ Icc a b, ‖x t‖ ≤ Rx)
    {mom : ℝ → ℝ} (hmom_def : ∀ t, mom t = ∫ u : V, ‖u‖ ∂(ν t : Measure V))
    (hmom_nn : ∀ t, 0 ≤ mom t) (hmom_int : IntegrableOn mom (Icc a b))
    (hμ_mom_le : ∀ n, ∀ t ∈ Icc a b, ∫ u : V, ‖u‖ ∂(μ_n n t : Measure V) ≤ 2 * mom t + ‖u₀‖)
    (hp_tend : ∀ᵐ t ∂volume.restrict (Icc a b),
      Tendsto (fun n ↦ ((ν t : Measure V) (Uball n)).toReal) atTop (𝓝 1))
    {g : ℝ → E → V → Y} (hg_c : Continuous (fun p : (ℝ × E) × V ↦ g p.1.1 p.1.2 p.2))
    (hg_bd : ∀ t ∈ Icc a b, ∀ z u, ‖g t z u‖ ≤ C * (1 + ‖z‖ + ‖u‖))
    (hμ_am : ∀ n, AEStronglyMeasurable
      (fun t ↦ ∫ u, g t (x t) u ∂(μ_n n t : Measure V)) (volume.restrict (Icc a b)))
    (hν_am : AEStronglyMeasurable
      (fun t ↦ ∫ u, g t (x t) u ∂(ν t : Measure V)) (volume.restrict (Icc a b))) :
    Tendsto (fun n ↦ ∫ t in Icc a b,
      ‖(∫ u, g t (x t) u ∂(μ_n n t : Measure V)) - ∫ u, g t (x t) u ∂(ν t : Measure V)‖)
      atTop (𝓝 0) := by
  let bound : ℝ → ℝ := fun t ↦ 3 * C * (1 + Rx + ‖u₀‖ + mom t)
  have hbound_int : IntegrableOn bound (Icc a b) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hmom_int).const_mul (3 * C)
  have h_zero : ∫ _t in Icc a b, (0 : ℝ) = 0 := by simp
  rw [← h_zero]
  refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
  · intro n; exact (hμ_am n |>.sub hν_am).norm
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hg_i_ν : Integrable (fun u ↦ g t (x t) u) (ν t : Measure V) :=
      integrable_of_linear_growth hg_c hg_bd ht (x t) (h_iu_ν t ht)
    have hg_i_μ : Integrable (fun u ↦ g t (x t) u) (μ_n n t : Measure V) :=
      integrable_of_linear_growth hg_c hg_bd ht (x t) (h_iu_μ n t ht)
    have hν_n : ‖∫ u, g t (x t) u ∂(ν t : Measure V)‖ ≤ C * (1 + Rx + mom t) := by
      calc _ ≤ ∫ u, ‖g t (x t) u‖ ∂(ν t : Measure V) := norm_integral_le_integral_norm _
        _ ≤ ∫ u, C * (1 + Rx + ‖u‖) ∂(ν t : Measure V) :=
            integral_mono hg_i_ν.norm
              (((integrable_const (1 + Rx)).add (h_iu_ν t ht)).const_mul C)
              fun u ↦ (hg_bd t ht _ u).trans
                (mul_le_mul_of_nonneg_left (by linarith [hRx t ht]) hC)
        _ = C * (1 + Rx + mom t) := by
            rw [integral_const_mul, integral_add (integrable_const _) (h_iu_ν t ht),
              integral_const, smul_eq_mul]; simp [hmom_def, Measure.real]
    have hμ_n : ‖∫ u, g t (x t) u ∂(μ_n n t : Measure V)‖ ≤ C * (1 + Rx + 2 * mom t + ‖u₀‖) := by
      calc _ ≤ ∫ u, ‖g t (x t) u‖ ∂(μ_n n t : Measure V) := norm_integral_le_integral_norm _
        _ ≤ ∫ u, C * (1 + Rx + ‖u‖) ∂(μ_n n t : Measure V) :=
            integral_mono hg_i_μ.norm
              (((integrable_const (1 + Rx)).add (h_iu_μ n t ht)).const_mul C)
              fun u ↦ (hg_bd t ht _ u).trans
                (mul_le_mul_of_nonneg_left (by linarith [hRx t ht]) hC)
        _ = C * (1 + Rx + ∫ u, ‖u‖ ∂(μ_n n t : Measure V)) := by
            rw [integral_const_mul, integral_add (integrable_const _) (h_iu_μ n t ht),
              integral_const, smul_eq_mul]; simp [Measure.real]
        _ ≤ C * (1 + Rx + 2 * mom t + ‖u₀‖) := by
            have := hμ_mom_le n t ht; nlinarith
    calc _ ≤ ‖∫ u, g t (x t) u ∂(μ_n n t : Measure V)‖ +
            ‖∫ u, g t (x t) u ∂(ν t : Measure V)‖ := norm_sub_le _ _
      _ ≤ bound t := by
          have hmt : 0 ≤ mom t := hmom_nn t
          dsimp only [bound]; nlinarith [hmt, norm_nonneg u₀, hRx_nn]
  · filter_upwards [h_supp_ae, hp_tend, ae_restrict_mem measurableSet_Icc] with t hsupp hpt ht
    have hg_i_ν : Integrable (fun u ↦ g t (x t) u) (ν t : Measure V) :=
      integrable_of_linear_growth hg_c hg_bd ht (x t) (h_iu_ν t ht)
    have h_res_tend : Tendsto (fun n ↦ ∫ u in Uball n, g t (x t) u ∂(ν t : Measure V))
        atTop (𝓝 (∫ u, g t (x t) u ∂(ν t : Measure V))) := by
      have h_ind : ∀ n, ∫ u in Uball n, g t (x t) u ∂(ν t : Measure V) =
          ∫ u, (Uball n).indicator (fun u ↦ g t (x t) u) u ∂(ν t : Measure V) := fun n ↦
        (integral_indicator (hUb_meas n)).symm
      simp_rw [h_ind]
      refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖g t (x t) u‖)
        (fun n ↦ (hg_c.comp ((continuous_const (y := (t, x t))).prodMk
          continuous_id)).aestronglyMeasurable.indicator (hUb_meas n))
        hg_i_ν.norm
        (fun n ↦ Eventually.of_forall fun u ↦ by by_cases h : u ∈ Uball n <;> simp [h]) ?_
      have hU_ae : ∀ᵐ u ∂(ν t : Measure V), u ∈ U_set := by rwa [ae_iff]
      filter_upwards [hU_ae] with u hu
      obtain ⟨N, hN⟩ := mem_iUnion.mp (hUb_iUnion.symm ▸ hu)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      simp [hUb_mono hn hN]
    have h_mu_tend : Tendsto (fun n ↦ ∫ u, g t (x t) u ∂(μ_n n t : Measure V))
        atTop (𝓝 (∫ u, g t (x t) u ∂(ν t : Measure V))) := by
      have h_ev : ∀ᶠ n in atTop, (2⁻¹ : ℝ≥0∞) ≤ (ν t : Measure V) (Uball n) := by
        have hgt : ∀ᶠ n in atTop, (1 / 2 : ℝ) < ((ν t : Measure V) (Uball n)).toReal :=
          hpt.eventually (Ioi_mem_nhds (by norm_num))
        filter_upwards [hgt] with n hn
        have h1 : ENNReal.ofReal (1 / 2 : ℝ) ≤
            ENNReal.ofReal ((ν t : Measure V) (Uball n)).toReal :=
          ENNReal.ofReal_le_ofReal hn.le
        rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
        have hthr : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
          simp [one_div, ENNReal.ofReal_inv_of_pos two_pos]
        exact hthr.trans_le h1
      have h_inv_tend : Tendsto (fun n ↦ (((ν t : Measure V) (Uball n)).toReal)⁻¹) atTop (𝓝 1) := by
        simpa using hpt.inv₀ (by norm_num)
      have h_smul : Tendsto (fun n ↦ (((ν t : Measure V) (Uball n)).toReal)⁻¹ •
          ∫ u in Uball n, g t (x t) u ∂(ν t : Measure V))
          atTop (𝓝 (∫ u, g t (x t) u ∂(ν t : Measure V))) := by
        simpa only [one_smul] using h_inv_tend.smul h_res_tend
      refine h_smul.congr' ?_
      filter_upwards [h_ev] with n hn
      rw [hμ_eq n t hn, integral_smul_measure, ENNReal.toReal_inv]
    exact (h_mu_tend.sub tendsto_const_nhds).norm.trans_eq (by simp)

/-- Admissible relaxed (Young-measure) pair over a possibly **unbounded** closed control subset
`U_set : Set V` of a finite-dimensional real normed space `V`, with `L¹` first control moment. -/
def IsNoncompactRelaxedAdmissible {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [MeasurableSpace V]
    (f : ℝ → E → V → E) (a b : ℝ) (x₀ : E)
    (K_state K_end : Set E) (U_set : Set V)
    (x : ℝ → E) (ν : ℝ → ProbabilityMeasure V) : Prop :=
  Measurable (fun t ↦ (ν t : Measure V)) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b), (ν t : Measure V) U_setᶜ = 0) ∧
    (∀ t ∈ Icc a b, Integrable (fun u : V ↦ ‖u‖) (ν t : Measure V)) ∧
    IntegrableOn (fun t ↦ ∫ u : V, ‖u‖ ∂(ν t : Measure V)) (Icc a b) ∧
    x a = x₀ ∧ AbsolutelyContinuousOnInterval x a b ∧
    (∀ t ∈ Icc a b, x t ∈ K_state) ∧ x b ∈ K_end ∧
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (relaxedDrift f ν t (x t)) t

/-- **Ordinary approximation of unbounded noncompact relaxed controls inside open state and
terminal constraints** ([warga1972]).
Given a Young-measure relaxed control `ν` supported on an unbounded closed control set `U_set`
with integrable first moment `∫_a^b ∫ ‖u‖ dν(t) dt < ∞`, truncates `ν` to compact balls
`U_R = U_set ∩ closedBall 0 R`, controls trajectory and cost error by dominated convergence and
Grönwall's inequality, and applies compact relaxation density inside open `(G_state, G_end)`. -/
@[main_result, cite warga1972
  "Chapter IV, Section IV.3, Approximation of noncompact relaxed controls"]
theorem exists_noncompact_ordinary_approx_of_relaxed
    {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (f : ℝ → E → V → E) (L : ℝ → E → V → ℝ) (Φ : E → ℝ)
    {a b : ℝ} (hab : a < b) (x₀ : E) {U_set : Set V}
    (hU_closed : IsClosed U_set) (hU_ne : U_set.Nonempty)
    {C L_x : ℝ} (hC : 0 ≤ C) (hLx : 0 ≤ L_x)
    (hf_cont : Continuous (fun p : (ℝ × E) × V ↦ f p.1.1 p.1.2 p.2))
    (hL_cont : Continuous (fun p : (ℝ × E) × V ↦ L p.1.1 p.1.2 p.2))
    (hΦ_cont : Continuous Φ)
    (hf_growth : ∀ t ∈ Icc a b, ∀ x u, ‖f t x u‖ ≤ C * (1 + ‖x‖ + ‖u‖))
    (hL_growth : ∀ t ∈ Icc a b, ∀ x u, |L t x u| ≤ C * (1 + ‖x‖ + ‖u‖))
    (hf_lip : ∀ t ∈ Icc a b, ∀ x₁ x₂ u, ‖f t x₁ u - f t x₂ u‖ ≤ L_x * ‖x₁ - x₂‖)
    (hL_lip : ∀ t ∈ Icc a b, ∀ x₁ x₂ u, |L t x₁ u - L t x₂ u| ≤ L_x * ‖x₁ - x₂‖)
    {G_state G_end : Set E} (hG_state : IsOpen G_state) (hG_end : IsOpen G_end)
    {x : ℝ → E} {ν : ℝ → ProbabilityMeasure V}
    (hadm : IsNoncompactRelaxedAdmissible f a b x₀ G_state G_end U_set x ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℝ) (y : ℝ → E) (u : ℝ → V),
      0 ≤ R ∧
      IsConstrainedBolzaAdmissible f a b x₀ G_state G_end (U_set ∩ closedBall 0 R) y u ∧
      (∀ t ∈ Icc a b, ‖y t - x t‖ ≤ ε) ∧
      |bolzaCost L Φ a b y u - relaxedBolzaCost L Φ a b x ν| ≤ ε := by
  classical
  obtain ⟨u₀, hu₀⟩ := hU_ne
  let R₀ : ℝ := max ‖u₀‖ 1
  let Uball : ℕ → Set V := fun n ↦ U_set ∩ closedBall 0 (R₀ + n)
  have hUb_cpt : ∀ n, IsCompact (Uball n) := fun n ↦
    (isCompact_closedBall (0 : V) (R₀ + n)).inter_left hU_closed
  have hUb_meas : ∀ n, MeasurableSet (Uball n) := fun n ↦
    hU_closed.measurableSet.inter measurableSet_closedBall
  have hUb_mem0 : ∀ n, u₀ ∈ Uball n := fun n ↦
    ⟨hu₀, by rw [mem_closedBall, dist_zero_right]; linarith [le_max_left ‖u₀‖ 1]⟩
  have hUb_mono : ∀ {n₁ n₂}, n₁ ≤ n₂ → Uball n₁ ⊆ Uball n₂ := fun {n₁ n₂} h v hv ↦
    ⟨hv.1, closedBall_subset_closedBall (by linarith [show (n₁ : ℝ) ≤ n₂ by exact_mod_cast h]) hv.2⟩
  have hUb_iUnion : (⋃ n : ℕ, Uball n) = U_set := by
    ext v; simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right, Uball]
    constructor
    · rintro ⟨_, hv, _⟩; exact hv
    · intro hv; obtain ⟨n, hn⟩ := exists_nat_ge ‖v‖
      exact ⟨n, hv, by linarith [le_max_right ‖u₀‖ 1]⟩
  let p_n : ℕ → ℝ → ℝ := fun n t ↦ ((ν t : Measure V) (Uball n)).toReal
  let thr : ℝ≥0∞ := 2⁻¹
  let μ_n : ℕ → ℝ → ProbabilityMeasure V := fun n t ↦
    if hpos : thr ≤ (ν t : Measure V) (Uball n) then
      ⟨((ν t : Measure V) (Uball n))⁻¹ • (ν t : Measure V).restrict (Uball n),
        ⟨by
          have hne0 : (ν t : Measure V) (Uball n) ≠ 0 := by
            intro h0; rw [h0] at hpos; simp [thr] at hpos
          rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
            ENNReal.inv_mul_cancel hne0 (measure_ne_top _ _)]⟩⟩
    else ⟨Measure.dirac u₀, inferInstance⟩
  have hμ_meas : ∀ n, Measurable fun t ↦ (μ_n n t : Measure V) := by
    intro n
    have h_mset : MeasurableSet {t : ℝ | thr ≤ (ν t : Measure V) (Uball n)} :=
      measurableSet_le measurable_const ((Measure.measurable_coe (hUb_meas n)).comp hadm.1)
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have h_eq : (fun t ↦ (μ_n n t : Measure V) S) =
        {t | thr ≤ (ν t : Measure V) (Uball n)}.indicator
          (fun t ↦ ((ν t : Measure V) (Uball n))⁻¹ * (ν t : Measure V) (S ∩ Uball n)) +
        {t | thr ≤ (ν t : Measure V) (Uball n)}ᶜ.indicator
          (fun _ ↦ Measure.dirac u₀ S) := by
      ext t; simp only [Pi.add_apply]
      by_cases ht : thr ≤ (ν t : Measure V) (Uball n)
      · have hnt : t ∉ {t : ℝ | thr ≤ (ν t : Measure V) (Uball n)}ᶜ := not_not.mpr ht
        rw [indicator_of_mem (show t ∈ {s : ℝ | thr ≤ (ν s : Measure V) (Uball n)} from ht),
          indicator_of_notMem hnt, add_zero]
        simp only [μ_n, ht, ↓reduceDIte, ProbabilityMeasure.coe_mk,
          Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS]
      · have htc : t ∈ {t : ℝ | thr ≤ (ν t : Measure V) (Uball n)}ᶜ := ht
        rw [indicator_of_notMem (show t ∉ {s : ℝ | thr ≤ (ν s : Measure V) (Uball n)} from ht),
          indicator_of_mem htc, zero_add]
        simp only [μ_n, ht, ↓reduceDIte, ProbabilityMeasure.coe_mk]
    rw [h_eq]
    exact (((Measure.measurable_coe (hUb_meas n)).comp hadm.1).inv.mul
      ((Measure.measurable_coe (hS.inter (hUb_meas n))).comp hadm.1) |>.indicator h_mset).add
      (measurable_const.indicator h_mset.compl)
  have hμ_supp : ∀ n t, (μ_n n t : Measure V) (Uball n)ᶜ = 0 := fun n t ↦ by
    by_cases ht : thr ≤ (ν t : Measure V) (Uball n)
    · simp only [μ_n, ht, ↓reduceDIte, ProbabilityMeasure.coe_mk,
        Measure.smul_apply, Measure.restrict_apply (hUb_meas n).compl,
        compl_inter_self, measure_empty, smul_zero]
    · simp only [μ_n, ht, ↓reduceDIte, ProbabilityMeasure.coe_mk,
        Measure.dirac_apply' _ (hUb_meas n).compl]
      exact indicator_of_notMem (show u₀ ∉ (Uball n)ᶜ by simpa using hUb_mem0 n) _
  have hx_cont : ContinuousOn x (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hadm.2.2.2.2.2.1.continuousOn
  obtain ⟨Rx_raw, hRx_raw⟩ := (isCompact_Icc.image_of_continuousOn hx_cont.norm).bddAbove
  let Rx : ℝ := max Rx_raw 0
  have hRx_nn : 0 ≤ Rx := le_max_right _ _
  have hRx : ∀ t ∈ Icc a b, ‖x t‖ ≤ Rx := fun t ht ↦ (hRx_raw ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  let mom : ℝ → ℝ := fun t ↦ ∫ u : V, ‖u‖ ∂(ν t : Measure V)
  have hmom_nn : ∀ t, 0 ≤ mom t := fun t ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hmom_int : IntegrableOn mom (Icc a b) := hadm.2.2.2.1
  have h_i_u_μ : ∀ n, ∀ t ∈ Icc a b, Integrable (fun u : V ↦ ‖u‖) (μ_n n t : Measure V) :=
    fun n t ht ↦ by
      by_cases hpos : thr ≤ (ν t : Measure V) (Uball n)
      · have hne0 : (ν t : Measure V) (Uball n) ≠ 0 := by
          intro h0; rw [h0] at hpos; simp [thr] at hpos
        simp only [μ_n, hpos, ↓reduceDIte, ProbabilityMeasure.coe_mk]
        exact ((hadm.2.2.1 t ht).mono_measure Measure.restrict_le_self).smul_measure
          (ENNReal.inv_ne_top.mpr hne0)
      · simp only [μ_n, hpos, ↓reduceDIte, ProbabilityMeasure.coe_mk]
        exact integrable_dirac (by simp [enorm_lt_top])
  have hμ_mom_le : ∀ n, ∀ t ∈ Icc a b,
      ∫ u : V, ‖u‖ ∂(μ_n n t : Measure V) ≤ 2 * mom t + ‖u₀‖ := fun n t ht ↦ by
    by_cases hpos : thr ≤ (ν t : Measure V) (Uball n)
    · have hp_ge : (1 / 2 : ℝ) ≤ p_n n t := by
        have := ENNReal.toReal_mono (measure_ne_top (ν t : Measure V) _) hpos
        simpa [p_n, thr] using this
      have hp_inv : (p_n n t)⁻¹ ≤ 2 := by
        have : (0 : ℝ) < p_n n t := by linarith
        rw [inv_le_iff_one_le_mul₀ this]; linarith
      simp only [μ_n, hpos, ↓reduceDIte, ProbabilityMeasure.coe_mk,
        integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
      calc (p_n n t)⁻¹ * ∫ u in Uball n, ‖u‖ ∂(ν t : Measure V)
          ≤ 2 * mom t := mul_le_mul hp_inv
              (setIntegral_le_integral (hadm.2.2.1 t ht)
                (Eventually.of_forall fun _ ↦ norm_nonneg _))
              (integral_nonneg fun _ ↦ norm_nonneg _) (by norm_num)
        _ ≤ 2 * mom t + ‖u₀‖ := by linarith [norm_nonneg u₀]
    · simp only [μ_n, hpos, ↓reduceDIte, ProbabilityMeasure.coe_mk, integral_dirac]
      linarith [hmom_nn t]
  have hp_tend : ∀ᵐ t ∂volume.restrict (Icc a b), Tendsto (fun n ↦ p_n n t) atTop (𝓝 1) := by
    filter_upwards [hadm.2.1] with t hsupp
    have h_u_eq : (ν t : Measure V) (⋃ n : ℕ, Uball n) = 1 := by
      rw [hUb_iUnion]
      have htot : (ν t : Measure V) univ = 1 := measure_univ
      have := measure_add_measure_compl (μ := (ν t : Measure V)) hU_closed.measurableSet
      rw [hsupp, add_zero, htot] at this; exact this
    have ht_e : Tendsto (fun n ↦ (ν t : Measure V) (Uball n)) atTop (𝓝 1) := by
      rw [← h_u_eq]; exact tendsto_measure_iUnion_atTop (fun _ _ h ↦ hUb_mono h)
    simpa only [Function.comp_def, p_n, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht_e
  have hμ_eq_pos : ∀ n t, thr ≤ (ν t : Measure V) (Uball n) →
      (μ_n n t : Measure V) =
        ((ν t : Measure V) (Uball n))⁻¹ • (ν t : Measure V).restrict (Uball n) :=
    fun n t hpos ↦ by simp only [μ_n, hpos, ↓reduceDIte, ProbabilityMeasure.coe_mk]
  have h_gap_open : ∃ δ₀ > 0, (∀ t ∈ Icc a b, closedBall (x t) δ₀ ⊆ G_state) ∧
      closedBall (x b) δ₀ ⊆ G_end := by
    have hK_cpt : IsCompact (x '' Icc a b) := isCompact_Icc.image_of_continuousOn hx_cont
    have hK_ne : (x '' Icc a b).Nonempty := ⟨x a, a, left_mem_Icc.mpr hab.le, rfl⟩
    have hδ₁ : ∃ δ₁ > 0, ∀ t ∈ Icc a b, closedBall (x t) δ₁ ⊆ G_state := by
      rcases G_stateᶜ.eq_empty_or_nonempty with hGc | hGc_ne
      · have : G_state = univ := by simpa [Set.compl_empty_iff] using hGc
        exact ⟨1, zero_lt_one, fun _ _ ↦ by simp [this]⟩
      · obtain ⟨z₀, hz₀, hz_min⟩ := hK_cpt.exists_isMinOn hK_ne
          (continuous_infDist_pt G_stateᶜ).continuousOn
        have hz_pos : 0 < infDist z₀ G_stateᶜ := by
          obtain ⟨t₀, ht₀, rfl⟩ := hz₀
          exact (hG_state.isClosed_compl.notMem_iff_infDist_pos hGc_ne).mp
            (not_not.mpr (hadm.2.2.2.2.2.2.1 t₀ ht₀))
        refine ⟨infDist z₀ G_stateᶜ / 2, half_pos hz_pos, fun t ht y hy ↦ ?_⟩
        by_contra hnot
        have h1 := infDist_le_dist_of_mem (x := x t) (show y ∈ G_stateᶜ from hnot)
        have h2 : dist (x t) y ≤ infDist z₀ G_stateᶜ / 2 := by
          simpa [mem_closedBall, dist_comm] using hy
        have h3 : infDist z₀ G_stateᶜ ≤ infDist (x t) G_stateᶜ := hz_min ⟨t, ht, rfl⟩
        linarith
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hδ₁
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hG_end (x b) hadm.2.2.2.2.2.2.2.1
    refine ⟨min δ₁ (δ₂ / 2), lt_min hδ₁_pos (half_pos hδ₂_pos),
      fun t ht ↦ (closedBall_subset_closedBall (min_le_left _ _)).trans (hδ₁ t ht),
      (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂_pos))).trans hδ₂⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_st, hδ₀_end⟩ := h_gap_open
  let tol : ℝ := min ε δ₀
  have htol_pos : 0 < tol := lt_min hε hδ₀_pos
  let xC : C(Icc a b, E) :=
    ⟨fun t ↦ x t.1, hx_cont.comp_continuous continuous_subtype_val Subtype.prop⟩
  let xExt : ℝ → E := IccExtend hab.le xC
  have hxExt_cont : Continuous xExt := xC.continuous.Icc_extend'
  have hxExt_eq : ∀ t ∈ Icc a b, xExt t = x t := fun t ht ↦ IccExtend_of_mem hab.le xC ht
  have h_f_int_x : (∀ t ∈ Icc a b, Integrable (fun u ↦ f t (x t) u) (ν t : Measure V)) ∧
      (∀ n, ∀ t ∈ Icc a b, Integrable (fun u ↦ f t (x t) u) (μ_n n t : Measure V)) :=
    ⟨fun t ht ↦ integrable_of_linear_growth hf_cont hf_growth ht (x t) (hadm.2.2.1 t ht),
     fun n t ht ↦ integrable_of_linear_growth hf_cont hf_growth ht (x t) (h_i_u_μ n t ht)⟩
  have h_L_int_x : (∀ t ∈ Icc a b, Integrable (fun u ↦ L t (x t) u) (ν t : Measure V)) ∧
      (∀ n, ∀ t ∈ Icc a b, Integrable (fun u ↦ L t (x t) u) (μ_n n t : Measure V)) :=
    ⟨fun t ht ↦ integrable_of_linear_growth hL_cont
       (fun s hs z u ↦ by simpa [Real.norm_eq_abs] using hL_growth s hs z u) ht (x t)
       (hadm.2.2.1 t ht),
     fun n t ht ↦ integrable_of_linear_growth hL_cont
       (fun s hs z u ↦ by simpa [Real.norm_eq_abs] using hL_growth s hs z u) ht (x t)
       (h_i_u_μ n t ht)⟩
  have h_f_am_ν : AEStronglyMeasurable
      (fun t ↦ relaxedDrift f ν t (x t)) (volume.restrict (Icc a b)) :=
    (aestronglyMeasurable_integral_of_continuous hab hadm.1 (fun _ ↦ inferInstance)
      (h := fun t u ↦ f t (xExt t) u)
      (hf_cont.comp
        ((continuous_fst.prodMk (hxExt_cont.comp continuous_fst)).prodMk continuous_snd))
      (fun t ht ↦ by simpa [hxExt_eq t ht] using h_f_int_x.1 t ht)).congr
      ((ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall fun t ht ↦ by simp [relaxedDrift, hxExt_eq t ht]))
  have h_f_am_μ : ∀ n, AEStronglyMeasurable
      (fun t ↦ relaxedDrift f (μ_n n) t (x t)) (volume.restrict (Icc a b)) := fun n ↦
    (aestronglyMeasurable_integral_of_continuous hab (hμ_meas n) (fun _ ↦ inferInstance)
      (h := fun t u ↦ f t (xExt t) u)
      (hf_cont.comp
        ((continuous_fst.prodMk (hxExt_cont.comp continuous_fst)).prodMk continuous_snd))
      (fun t ht ↦ by simpa [hxExt_eq t ht] using h_f_int_x.2 n t ht)).congr
      ((ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall fun t ht ↦ by simp [relaxedDrift, hxExt_eq t ht]))
  have h_L_am_ν : AEStronglyMeasurable
      (fun t ↦ relaxedCost L ν t (x t)) (volume.restrict (Icc a b)) :=
    (aestronglyMeasurable_integral_real_of_continuous hab hadm.1 (fun _ ↦ inferInstance)
      (h := fun t u ↦ L t (xExt t) u)
      (hL_cont.comp
        ((continuous_fst.prodMk (hxExt_cont.comp continuous_fst)).prodMk continuous_snd))
      (fun t ht ↦ by simpa [hxExt_eq t ht] using h_L_int_x.1 t ht)).congr
      ((ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall fun t ht ↦ by simp [relaxedCost, hxExt_eq t ht]))
  have h_L_am_μ : ∀ n, AEStronglyMeasurable
      (fun t ↦ relaxedCost L (μ_n n) t (x t)) (volume.restrict (Icc a b)) := fun n ↦
    (aestronglyMeasurable_integral_real_of_continuous hab (hμ_meas n) (fun _ ↦ inferInstance)
      (h := fun t u ↦ L t (xExt t) u)
      (hL_cont.comp
        ((continuous_fst.prodMk (hxExt_cont.comp continuous_fst)).prodMk continuous_snd))
      (fun t ht ↦ by simpa [hxExt_eq t ht] using h_L_int_x.2 n t ht)).congr
      ((ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall fun t ht ↦ by simp [relaxedCost, hxExt_eq t ht]))
  have h_f_tend : Tendsto (fun n ↦ ∫ t in Icc a b,
      ‖relaxedDrift f (μ_n n) t (x t) - relaxedDrift f ν t (x t)‖) atTop (𝓝 0) :=
    tendsto_l1_trunc_measure hC hRx_nn hUb_meas hUb_mono hUb_iUnion hadm.2.1 hadm.2.2.1 h_i_u_μ
      hμ_eq_pos hRx (fun _ ↦ rfl) hmom_nn hmom_int hμ_mom_le hp_tend hf_cont hf_growth h_f_am_μ
      h_f_am_ν
  have h_L_tend : Tendsto (fun n ↦ ∫ t in Icc a b,
      |relaxedCost L (μ_n n) t (x t) - relaxedCost L ν t (x t)|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs, relaxedCost] using
      tendsto_l1_trunc_measure hC hRx_nn hUb_meas hUb_mono hUb_iUnion hadm.2.1 hadm.2.2.1 h_i_u_μ
        hμ_eq_pos hRx (fun _ ↦ rfl) hmom_nn hmom_int hμ_mom_le hp_tend hL_cont
        (fun t ht z u ↦ by simpa [Real.norm_eq_abs] using hL_growth t ht z u) h_L_am_μ h_L_am_ν
  have hf_car : ∀ n, ODE.IsCaratheodoryLipschitzOn (relaxedDrift f (μ_n n)) a b (fun _ ↦ L_x) := by
    intro n
    refine ⟨hab.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hLx, ?_, ?_, ?_⟩
    · intro z
      exact aestronglyMeasurable_integral_of_continuous hab (hμ_meas n) (fun _ ↦ inferInstance)
        (h := fun t u ↦ f t z u)
        (hf_cont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
        (fun t ht ↦ integrable_of_linear_growth hf_cont hf_growth ht z (h_i_u_μ n t ht))
    · have h0_am := aestronglyMeasurable_integral_of_continuous hab (hμ_meas n)
        (fun _ ↦ inferInstance) (h := fun t u ↦ f t 0 u)
        (hf_cont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
        (fun t ht ↦ integrable_of_linear_growth hf_cont hf_growth ht 0 (h_i_u_μ n t ht))
      refine (((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 1 + ‖u₀‖)).add
        (hmom_int.const_mul 2)).const_mul C).mono' h0_am ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have h0_i := integrable_of_linear_growth hf_cont hf_growth ht 0 (h_i_u_μ n t ht)
      calc ‖relaxedDrift f (μ_n n) t 0‖
          ≤ ∫ u, ‖f t 0 u‖ ∂(μ_n n t : Measure V) := norm_integral_le_integral_norm _
        _ ≤ ∫ u, C * (1 + ‖u‖) ∂(μ_n n t : Measure V) :=
            integral_mono h0_i.norm (((integrable_const 1).add (h_i_u_μ n t ht)).const_mul C)
              fun u ↦ by simpa using hf_growth t ht 0 u
        _ = C * (1 + ∫ u, ‖u‖ ∂(μ_n n t : Measure V)) := by
            rw [integral_const_mul, integral_add (integrable_const _) (h_i_u_μ n t ht),
              integral_const, smul_eq_mul]; simp [Measure.real]
        _ ≤ C * (1 + ‖u₀‖ + 2 * mom t) := by
            have := hμ_mom_le n t ht; nlinarith
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht z₁ z₂
      have h1 := integrable_of_linear_growth hf_cont hf_growth ht z₁ (h_i_u_μ n t ht)
      have h2 := integrable_of_linear_growth hf_cont hf_growth ht z₂ (h_i_u_μ n t ht)
      dsimp only [relaxedDrift]
      rw [← integral_sub h1 h2]
      calc ‖∫ u, (f t z₁ u - f t z₂ u) ∂(μ_n n t : Measure V)‖
          ≤ ∫ u, ‖f t z₁ u - f t z₂ u‖ ∂(μ_n n t : Measure V) := norm_integral_le_integral_norm _
        _ ≤ ∫ _u, L_x * ‖z₁ - z₂‖ ∂(μ_n n t : Measure V) :=
            integral_mono (h1.sub h2).norm (integrable_const _) fun u ↦ hf_lip t ht z₁ z₂ u
        _ = L_x * ‖z₁ - z₂‖ := by simp [Measure.real]
  let x_n : ℕ → ℝ → E := fun n ↦ (hf_car n).forwardSol x₀
  let err_f : ℕ → ℝ := fun n ↦
    ∫ t in Icc a b, ‖relaxedDrift f (μ_n n) t (x t) - relaxedDrift f ν t (x t)‖
  let err_L : ℕ → ℝ := fun n ↦
    ∫ t in Icc a b, |relaxedCost L (μ_n n) t (x t) - relaxedCost L ν t (x t)|
  let sup_d : ℕ → ℝ := fun n ↦ err_f n * Real.exp (L_x * (b - a))
  have hx_n_dist : ∀ n, ∀ t ∈ Icc a b, ‖x_n n t - x t‖ ≤ sup_d n := by
    intro n
    have hfx_int : IntegrableOn (fun s ↦ relaxedDrift f ν s (x s)) (Icc a b) := by
      refine (((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 1 + Rx)).add
        hmom_int).const_mul C).mono' h_f_am_ν ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      calc ‖relaxedDrift f ν s (x s)‖
          ≤ ∫ u, ‖f s (x s) u‖ ∂(ν s : Measure V) := norm_integral_le_integral_norm _
        _ ≤ ∫ u, C * (1 + Rx + ‖u‖) ∂(ν s : Measure V) :=
            integral_mono (h_f_int_x.1 s hs).norm
              (((integrable_const (1 + Rx)).add (hadm.2.2.1 s hs)).const_mul C)
              fun u ↦ (hf_growth s hs _ u).trans
                (mul_le_mul_of_nonneg_left (by linarith [hRx s hs]) hC)
        _ = C * (1 + Rx + mom s) := by
            rw [integral_const_mul, integral_add (integrable_const _) (hadm.2.2.1 s hs),
              integral_const, smul_eq_mul]; simp [mom, Measure.real]
    have hx_inteq : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, relaxedDrift f ν s (x s) := by
      intro t ht
      simpa only [hadm.2.2.2.2.1] using
        (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab.le
          hfx_int).mp ⟨hadm.2.2.2.2.2.1, hadm.2.2.2.2.2.2.2.2⟩ t ht
    have hgr_le : ∀ t ∈ Icc a b,
        ‖x_n n t - x t‖ ≤ err_f n + ∫ s in a..t, L_x * ‖x_n n s - x s‖ := by
      intro t ht
      have h1 : x_n n t = x₀ + ∫ s in a..t, relaxedDrift f (μ_n n) s (x_n n s) :=
        (hf_car n).forwardSol_eq_add_intervalIntegral x₀ t ht
      have h2 := hx_inteq t ht
      rw [h1, h2, add_sub_add_left_eq_sub]
      have h_i1 : IntervalIntegrable (fun s ↦ relaxedDrift f (μ_n n) s (x_n n s)) volume a t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (((hf_car n).integrableOn_comp ((hf_car n).continuousOn_forwardSol x₀)).mono_set
            (Icc_subset_Icc_right ht.2))
      have h_i2 : IntervalIntegrable (fun s ↦ relaxedDrift f ν s (x s)) volume a t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hfx_int.mono_set (Icc_subset_Icc_right ht.2))
      have h_ix : IntervalIntegrable (fun s ↦ relaxedDrift f (μ_n n) s (x s)) volume a t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (((hf_car n).integrableOn_comp hx_cont).mono_set (Icc_subset_Icc_right ht.2))
      rw [← intervalIntegral.integral_sub h_i1 h_i2]
      have h_split : (fun s ↦ relaxedDrift f (μ_n n) s (x_n n s) - relaxedDrift f ν s (x s)) =
          fun s ↦ (relaxedDrift f (μ_n n) s (x_n n s) - relaxedDrift f (μ_n n) s (x s)) +
            (relaxedDrift f (μ_n n) s (x s) - relaxedDrift f ν s (x s)) := by
        ext s; abel
      rw [h_split, intervalIntegral.integral_add (h_i1.sub h_ix) (h_ix.sub h_i2)]
      have h_d_int : IntervalIntegrable (fun s ↦ L_x * ‖x_n n s - x s‖) volume a t :=
        ((((hf_car n).continuousOn_forwardSol x₀).sub hx_cont).norm.const_mul L_x
          |>.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have h_e_int : IntegrableOn
          (fun s ↦ ‖relaxedDrift f (μ_n n) s (x s) - relaxedDrift f ν s (x s)‖) (Icc a b) :=
        (((hf_car n).integrableOn_comp hx_cont).sub hfx_int).norm
      have h_part1 : ‖∫ s in a..t, (relaxedDrift f (μ_n n) s (x_n n s) -
          relaxedDrift f (μ_n n) s (x s))‖ ≤ ∫ s in a..t, L_x * ‖x_n n s - x s‖ := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ h_d_int
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hf_car n).ae_lipschitz]
          with s hslip hs
        exact hslip ⟨hs.1.le, hs.2.trans ht.2⟩ (x_n n s) (x s)
      have h_part2 : ‖∫ s in a..t, (relaxedDrift f (μ_n n) s (x s) -
          relaxedDrift f ν s (x s))‖ ≤ err_f n := by
        calc _ ≤ ∫ s in a..t, ‖relaxedDrift f (μ_n n) s (x s) - relaxedDrift f ν s (x s)‖ :=
              intervalIntegral.norm_integral_le_integral_norm ht.1
          _ = ∫ s in Ioc a t, ‖relaxedDrift f (μ_n n) s (x s) - relaxedDrift f ν s (x s)‖ :=
              intervalIntegral.integral_of_le ht.1
          _ ≤ err_f n := setIntegral_mono_set h_e_int
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩)
      exact (norm_add_le _ _).trans (by linarith)
    intro t ht
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (((hf_car n).continuousOn_forwardSol x₀).sub hx_cont).norm
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hLx) hgr_le t ht
    have h_exp : ∫ _s in a..t, L_x ≤ L_x * (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; nlinarith [ht.2]
    have h_err_nn : 0 ≤ err_f n := integral_nonneg fun _ ↦ norm_nonneg _
    exact hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_exp) h_err_nn)
  have hsup_tend : Tendsto sup_d atTop (𝓝 0) := by
    simpa [sup_d] using h_f_tend.mul_const (Real.exp (L_x * (b - a)))
  have hxb_tend : Tendsto (fun n ↦ x_n n b) atTop (𝓝 (x b)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ hx_n_dist n b (right_mem_Icc.mpr hab.le)) hsup_tend
  have hΦ_tend : Tendsto (fun n ↦ |Φ (x_n n b) - Φ (x b)|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ Φ (x_n n b) - Φ (x b)) atTop (𝓝 (Φ (x b) - Φ (x b))) :=
      ((hΦ_cont.tendsto (x b)).comp hxb_tend).sub tendsto_const_nhds
    simpa only [sub_self, norm_zero, Real.norm_eq_abs] using h1.norm
  have hcost_err_tend : Tendsto
      (fun n ↦ |relaxedBolzaCost L Φ a b (x_n n) (μ_n n) - relaxedBolzaCost L Φ a b x ν|)
      atTop (𝓝 0) := by
    have h_up_tend : Tendsto
        (fun n ↦ |Φ (x_n n b) - Φ (x b)| + L_x * (b - a) * sup_d n + err_L n)
        atTop (𝓝 0) := by
      simpa using (hΦ_tend.add (hsup_tend.const_mul (L_x * (b - a)))).add h_L_tend
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) h_up_tend
    have hL_ν_int : IntegrableOn (fun s ↦ relaxedCost L ν s (x s)) (Icc a b) := by
      refine (((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 1 + Rx)).add
        hmom_int).const_mul C).mono' h_L_am_ν ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs]
      calc |relaxedCost L ν s (x s)|
          ≤ ∫ u, |L s (x s) u| ∂(ν s : Measure V) := abs_integral_le_integral_abs
        _ ≤ ∫ u, C * (1 + Rx + ‖u‖) ∂(ν s : Measure V) :=
            integral_mono (h_L_int_x.1 s hs).abs
              (((integrable_const (1 + Rx)).add (hadm.2.2.1 s hs)).const_mul C)
              fun u ↦ (hL_growth s hs _ u).trans
                (mul_le_mul_of_nonneg_left (by linarith [hRx s hs]) hC)
        _ = C * (1 + Rx + mom s) := by
            rw [integral_const_mul, integral_add (integrable_const _) (hadm.2.2.1 s hs),
              integral_const, smul_eq_mul]; simp [mom, Measure.real]
    have hL_μx_int : IntegrableOn (fun s ↦ relaxedCost L (μ_n n) s (x s)) (Icc a b) := by
      refine (((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := 1 + Rx + ‖u₀‖)).add
        (hmom_int.const_mul 2)).const_mul C).mono' (h_L_am_μ n) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs]
      calc |relaxedCost L (μ_n n) s (x s)|
          ≤ ∫ u, |L s (x s) u| ∂(μ_n n s : Measure V) := abs_integral_le_integral_abs
        _ ≤ ∫ u, C * (1 + Rx + ‖u‖) ∂(μ_n n s : Measure V) :=
            integral_mono (h_L_int_x.2 n s hs).abs
              (((integrable_const (1 + Rx)).add (h_i_u_μ n s hs)).const_mul C)
              fun u ↦ (hL_growth s hs _ u).trans
                (mul_le_mul_of_nonneg_left (by linarith [hRx s hs]) hC)
        _ = C * (1 + Rx + ∫ u, ‖u‖ ∂(μ_n n s : Measure V)) := by
            rw [integral_const_mul, integral_add (integrable_const _) (h_i_u_μ n s hs),
              integral_const, smul_eq_mul]; simp [Measure.real]
        _ ≤ C * (1 + Rx + ‖u₀‖ + 2 * mom s) := by
            have := hμ_mom_le n s hs; nlinarith
    have hxn_cont : ContinuousOn (x_n n) (Icc a b) := (hf_car n).continuousOn_forwardSol x₀
    let xnC : C(Icc a b, E) := ⟨fun t ↦ x_n n t.1,
      hxn_cont.comp_continuous continuous_subtype_val Subtype.prop⟩
    have hL_μxn_int : IntegrableOn (fun s ↦ relaxedCost L (μ_n n) s (x_n n s)) (Icc a b) := by
      have h_am := aestronglyMeasurable_integral_real_of_continuous hab (hμ_meas n)
        (fun _ ↦ inferInstance) (h := fun t u ↦ L t (IccExtend hab.le xnC t) u)
        (hL_cont.comp
          ((continuous_fst.prodMk (xnC.continuous.Icc_extend'.comp continuous_fst)).prodMk
            continuous_snd))
        (fun t ht ↦ by
          rw [IccExtend_of_mem hab.le xnC ht]
          exact integrable_of_linear_growth hL_cont
            (fun s hs z u ↦ by simpa [Real.norm_eq_abs] using hL_growth s hs z u) ht (x_n n t)
            (h_i_u_μ n t ht))
      have h_am' := h_am.congr ((ae_restrict_iff' measurableSet_Icc).mpr
        (Eventually.of_forall fun t ht ↦ by
          change ∫ u, L t (IccExtend hab.le xnC t) u ∂(μ_n n t : Measure V) =
            ∫ u, L t (x_n n t) u ∂(μ_n n t : Measure V)
          rw [show IccExtend hab.le xnC t = x_n n t from IccExtend_of_mem hab.le xnC ht]))
      refine (IntegrableOn.add hL_μx_int.norm (integrableOn_const (hs := measure_Icc_lt_top.ne)
        (C := L_x * sup_d n))).mono' h_am' ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have h_i1 := integrable_of_linear_growth hL_cont
        (fun r hr z u ↦ by simpa [Real.norm_eq_abs] using hL_growth r hr z u) hs (x_n n s)
        (h_i_u_μ n s hs)
      have h_i2 := h_L_int_x.2 n s hs
      have h_diff : |relaxedCost L (μ_n n) s (x_n n s) - relaxedCost L (μ_n n) s (x s)| ≤
          L_x * sup_d n := by
        dsimp only [relaxedCost]
        rw [← integral_sub h_i1 h_i2]
        calc _ ≤ ∫ u, |L s (x_n n s) u - L s (x s) u| ∂(μ_n n s : Measure V) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _u, L_x * ‖x_n n s - x s‖ ∂(μ_n n s : Measure V) :=
              integral_mono (h_i1.sub h_i2).abs (integrable_const _) fun u ↦ hL_lip s hs _ _ u
          _ = L_x * ‖x_n n s - x s‖ := by simp [Measure.real]
          _ ≤ L_x * sup_d n := mul_le_mul_of_nonneg_left (hx_n_dist n s hs) hLx
      have htri := abs_sub_abs_le_abs_sub (relaxedCost L (μ_n n) s (x_n n s))
        (relaxedCost L (μ_n n) s (x s))
      linarith [le_abs_self (relaxedCost L (μ_n n) s (x s))]
    dsimp only [relaxedBolzaCost]
    have h_sub_eq : (Φ (x_n n b) + ∫ s in a..b, relaxedCost L (μ_n n) s (x_n n s)) -
        (Φ (x b) + ∫ s in a..b, relaxedCost L ν s (x s)) =
        (Φ (x_n n b) - Φ (x b)) +
          ((∫ s in a..b, (relaxedCost L (μ_n n) s (x_n n s) - relaxedCost L (μ_n n) s (x s))) +
            (∫ s in a..b, (relaxedCost L (μ_n n) s (x s) - relaxedCost L ν s (x s)))) := by
      have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hL_μxn_int
      have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hL_μx_int
      have hi3 := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hL_ν_int
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_sub hi2 hi3]; ring
    rw [h_sub_eq]
    have hp1 : |∫ s in a..b, (relaxedCost L (μ_n n) s (x_n n s) -
        relaxedCost L (μ_n n) s (x s))| ≤ L_x * (b - a) * sup_d n := by
      calc _ ≤ ∫ s in a..b, |relaxedCost L (μ_n n) s (x_n n s) -
              relaxedCost L (μ_n n) s (x s)| :=
            intervalIntegral.abs_integral_le_integral_abs hab.le
        _ ≤ ∫ _s in a..b, L_x * sup_d n := by
            refine intervalIntegral.integral_mono_ae_restrict hab.le
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
                (hL_μxn_int.sub hL_μx_int).abs) intervalIntegrable_const ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            have h_i1 := integrable_of_linear_growth hL_cont
              (fun r hr z u ↦ by simpa [Real.norm_eq_abs] using hL_growth r hr z u) hs (x_n n s)
              (h_i_u_μ n s hs)
            have h_i2 := h_L_int_x.2 n s hs
            dsimp only [relaxedCost]
            rw [← integral_sub h_i1 h_i2]
            calc _ ≤ ∫ u, |L s (x_n n s) u - L s (x s) u| ∂(μ_n n s : Measure V) :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _u, L_x * ‖x_n n s - x s‖ ∂(μ_n n s : Measure V) :=
                  integral_mono (h_i1.sub h_i2).abs (integrable_const _)
                    fun u ↦ hL_lip s hs _ _ u
              _ = L_x * ‖x_n n s - x s‖ := by simp [Measure.real]
              _ ≤ L_x * sup_d n := mul_le_mul_of_nonneg_left (hx_n_dist n s hs) hLx
        _ = L_x * (b - a) * sup_d n := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hp2 : |∫ s in a..b, (relaxedCost L (μ_n n) s (x s) -
        relaxedCost L ν s (x s))| ≤ err_L n := by
      calc _ ≤ ∫ s in a..b, |relaxedCost L (μ_n n) s (x s) - relaxedCost L ν s (x s)| :=
            intervalIntegral.abs_integral_le_integral_abs hab.le
        _ = ∫ s in Ioc a b, |relaxedCost L (μ_n n) s (x s) - relaxedCost L ν s (x s)| :=
            intervalIntegral.integral_of_le hab.le
        _ ≤ err_L n := setIntegral_mono_set (hL_μx_int.sub hL_ν_int).abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _) Ioc_subset_Icc_self.eventuallyLE
    calc _ ≤ |Φ (x_n n b) - Φ (x b)| +
            |(∫ s in a..b, (relaxedCost L (μ_n n) s (x_n n s) - relaxedCost L (μ_n n) s (x s))) +
              (∫ s in a..b, (relaxedCost L (μ_n n) s (x s) - relaxedCost L ν s (x s)))| :=
          abs_add_le _ _
      _ ≤ |Φ (x_n n b) - Φ (x b)| +
            (|∫ s in a..b, (relaxedCost L (μ_n n) s (x_n n s) - relaxedCost L (μ_n n) s (x s))| +
              |∫ s in a..b, (relaxedCost L (μ_n n) s (x s) - relaxedCost L ν s (x s))|) := by
          gcongr; exact abs_add_le _ _
      _ ≤ |Φ (x_n n b) - Φ (x b)| + L_x * (b - a) * sup_d n + err_L n := by linarith
  have h_ev_x : ∀ᶠ n in atTop, sup_d n ≤ tol / 2 :=
    (hsup_tend.eventually (Iio_mem_nhds (half_pos htol_pos))).mono fun _ h ↦ h.le
  have h_ev_c : ∀ᶠ n in atTop,
      |relaxedBolzaCost L Φ a b (x_n n) (μ_n n) - relaxedBolzaCost L Φ a b x ν| ≤ tol / 2 :=
    (hcost_err_tend.eventually (Iio_mem_nhds (half_pos htol_pos))).mono fun _ h ↦ h.le
  obtain ⟨n, hn_x, hn_c⟩ := (h_ev_x.and h_ev_c).exists
  have : CompactSpace ↥(Uball n) := isCompact_iff_compactSpace.mp (hUb_cpt n)
  have : Nonempty ↥(Uball n) := ⟨⟨u₀, hUb_mem0 n⟩⟩
  have h_emb : MeasurableEmbedding (Subtype.val : ↥(Uball n) → V) :=
    MeasurableEmbedding.subtype_coe (hUb_meas n)
  let μ_sub : ℝ → ProbabilityMeasure ↥(Uball n) := fun t ↦
    ⟨Measure.comap (Subtype.val : ↥(Uball n) → V) (μ_n n t : Measure V),
      ⟨by
        rw [Measure.comap_apply _ Subtype.val_injective (fun s hs ↦ h_emb.measurableSet_image' hs)
          _ MeasurableSet.univ, image_univ, Subtype.range_coe]
        have htot : (μ_n n t : Measure V) univ = 1 := measure_univ
        have := measure_add_measure_compl (μ := (μ_n n t : Measure V)) (hUb_meas n)
        rw [hμ_supp n t, add_zero, htot] at this; exact this⟩⟩
  have hμ_sub_map : ∀ t, Measure.map (Subtype.val : ↥(Uball n) → V) (μ_sub t : Measure ↥(Uball n)) =
      (μ_n n t : Measure V) := fun t ↦ by
    ext S hS
    rw [Measure.map_apply h_emb.measurable hS]
    change Measure.comap Subtype.val (μ_n n t : Measure V) (Subtype.val ⁻¹' S) = _
    rw [Measure.comap_apply _ Subtype.val_injective (fun s hs ↦ h_emb.measurableSet_image' hs)
      _ (h_emb.measurable hS), Subtype.image_preimage_coe]
    have h_split := measure_inter_add_sdiff (μ := (μ_n n t : Measure V)) S (hUb_meas n)
    have h_diff0 : (μ_n n t : Measure V) (S \ Uball n) = 0 :=
      measure_mono_null (fun _ hv ↦ hv.2) (hμ_supp n t)
    rw [h_diff0, add_zero] at h_split
    rw [inter_comm]; exact h_split
  have hμ_sub_meas : Measurable (fun t ↦ (μ_sub t : Measure ↥(Uball n))) := by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have heq : (fun t ↦ (μ_sub t : Measure ↥(Uball n)) S) =
        fun t ↦ (μ_n n t : Measure V) (Subtype.val '' S) := by
      ext t
      exact Measure.comap_apply _ Subtype.val_injective
        (fun s hs ↦ h_emb.measurableSet_image' hs) _ hS
    rw [heq]
    exact (Measure.measurable_coe (h_emb.measurableSet_image' hS)).comp (hμ_meas n)
  have hμ_sub_rc : IsRelaxedControl μ_sub := fun φ ↦ by
    have hφ_int : ∀ t, Integrable φ (μ_sub t : Measure ↥(Uball n)) := fun t ↦
      φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have heq : (fun t ↦ ∫ u, φ u ∂(μ_sub t : Measure ↥(Uball n))) =
        fun t ↦ if Integrable φ (μ_sub t : Measure ↥(Uball n)) then
          ∫ u, φ u ∂(μ_sub t : Measure ↥(Uball n)) else 0 := by
      ext t; simp [hφ_int t]
    rw [heq]
    exact measurable_integral_real_of_measurable_measure hμ_sub_meas φ.continuous.measurable
  let f_sub : ℝ → E → ↥(Uball n) → E := fun t z u ↦ f t z u.1
  let L_sub : ℝ → E → ↥(Uball n) → ℝ := fun t z u ↦ L t z u.1
  have hdrift_eq : ∀ t z, relaxedDrift f_sub μ_sub t z = relaxedDrift f (μ_n n) t z := by
    intro t z; dsimp only [relaxedDrift, f_sub]
    rw [← hμ_sub_map t]
    exact (integral_map h_emb.measurable.aemeasurable
      (hf_cont.comp ((continuous_const (y := (t, z))).prodMk continuous_id)).aestronglyMeasurable
      ).symm
  have hcost_eq : ∀ t z, relaxedCost L_sub μ_sub t z = relaxedCost L (μ_n n) t z := by
    intro t z; dsimp only [relaxedCost, L_sub]
    rw [← hμ_sub_map t]
    exact (integral_map h_emb.measurable.aemeasurable
      (hL_cont.comp ((continuous_const (y := (t, z))).prodMk continuous_id)).aestronglyMeasurable
      ).symm
  have hadm_sub : IsRelaxedAdmissiblePair f_sub a b x₀ (x_n n) μ_sub :=
    ⟨hμ_sub_rc, (hf_car n).forwardSol_initial x₀,
      (hf_car n).absolutelyContinuousOnInterval_forwardSol x₀,
      ((hf_car n).forwardSol_ae_hasDerivAt x₀).mono fun t ht ↦ by rwa [hdrift_eq]⟩
  have hxn_state : ∀ t ∈ Icc a b, x_n n t ∈ G_state := fun t ht ↦
    hδ₀_st t ht (by
      rw [mem_closedBall, dist_eq_norm]
      exact (hx_n_dist n t ht).trans (by linarith [min_le_right ε δ₀]))
  have hxn_end : x_n n b ∈ G_end :=
    hδ₀_end (by
      rw [mem_closedBall, dist_eq_norm]
      exact (hx_n_dist n b (right_mem_Icc.mpr hab.le)).trans (by linarith [min_le_right ε δ₀]))
  have hf_sub_gr : ∀ t ∈ Icc a b, ∀ z (u : ↥(Uball n)),
      ‖f_sub t z u‖ ≤ (C * (1 + (R₀ + n))) * (1 + ‖z‖) := fun t ht z u ↦ by
    have hu_n : ‖(u : V)‖ ≤ R₀ + n := by simpa [mem_closedBall, dist_zero_right] using u.2.2
    have hRnn : 0 ≤ R₀ + n := by linarith [le_max_right ‖u₀‖ 1, Nat.cast_nonneg (α := ℝ) n]
    calc ‖f t z u.1‖ ≤ C * (1 + ‖z‖ + ‖u.1‖) := hf_growth t ht z u.1
      _ ≤ C * (1 + ‖z‖ + (R₀ + n)) := by gcongr
      _ ≤ (C * (1 + (R₀ + n))) * (1 + ‖z‖) := by
          nlinarith [mul_nonneg hC (mul_nonneg hRnn (norm_nonneg z))]
  obtain ⟨y, u_sub, hadm_y, hy_state, hy_end, hy_dist, hy_cost⟩ :=
    exists_ordinary_approx_in_open_constraints f_sub L_sub Φ hab x₀
      (mul_nonneg hC (by linarith [le_max_right ‖u₀‖ 1, Nat.cast_nonneg (α := ℝ) n])) hLx
      (hf_cont.comp ((continuous_fst.prodMk continuous_snd).comp continuous_fst |>.prodMk
        (continuous_subtype_val.comp continuous_snd)))
      (hL_cont.comp ((continuous_fst.prodMk continuous_snd).comp continuous_fst |>.prodMk
        (continuous_subtype_val.comp continuous_snd)))
      hΦ_cont hf_sub_gr (fun t ht x₁ x₂ u ↦ hf_lip t ht x₁ x₂ u.1)
      hG_state hG_end hadm_sub hxn_state hxn_end (half_pos htol_pos)
  refine ⟨R₀ + n, y, fun t ↦ (u_sub t).1,
    by linarith [le_max_right ‖u₀‖ 1, Nat.cast_nonneg (α := ℝ) n],
    ⟨continuous_subtype_val.measurable.comp hadm_y.1, fun t _ ↦ (u_sub t).2,
      hadm_y.2.1, hadm_y.2.2.1, hy_state, hy_end, hadm_y.2.2.2⟩,
    fun t ht ↦ ?_, ?_⟩
  · calc ‖y t - x t‖ ≤ ‖y t - x_n n t‖ + ‖x_n n t - x t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ tol / 2 + tol / 2 := add_le_add (hy_dist t ht) ((hx_n_dist n t ht).trans hn_x)
      _ = tol := by ring
      _ ≤ ε := min_le_left _ _
  · have h_rbc_eq : relaxedBolzaCost L_sub Φ a b (x_n n) μ_sub =
        relaxedBolzaCost L Φ a b (x_n n) (μ_n n) := by
      simp only [relaxedBolzaCost]; congr 1
      exact intervalIntegral.integral_congr fun t _ ↦ hcost_eq t (x_n n t)
    have h_bc_eq : bolzaCost L_sub Φ a b y u_sub = bolzaCost L Φ a b y (fun t ↦ (u_sub t).1) := rfl
    rw [h_rbc_eq, h_bc_eq] at hy_cost
    calc |bolzaCost L Φ a b y (fun t ↦ (u_sub t).1) - relaxedBolzaCost L Φ a b x ν|
        ≤ |bolzaCost L Φ a b y (fun t ↦ (u_sub t).1) -
            relaxedBolzaCost L Φ a b (x_n n) (μ_n n)| +
          |relaxedBolzaCost L Φ a b (x_n n) (μ_n n) - relaxedBolzaCost L Φ a b x ν| :=
          abs_sub_le _ _ _
      _ ≤ tol / 2 + tol / 2 := add_le_add hy_cost hn_c
      _ = tol := by ring
      _ ≤ ε := min_le_left _ _

end NoncompactRelaxed

end OptimizationDynamics.OptimalControl
