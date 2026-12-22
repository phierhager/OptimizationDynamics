/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.OpenLoop
import OptimizationDynamics.Foundations.Topology.ContinuousMap.Ascoli
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.Rademacher
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.Nonautonomous
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Selection

/-! # Filippov measurable selection and Filippov–Cesari existence theorem

Filippov's implicit measurable selection theorem and the Filippov–Cesari optimal control
existence theorem for finite-dimensional nonautonomous Bolza problems over compact control
spaces under the Cesari convexity condition on the velocity-cost epigraph.

## Main results
- `OptimizationDynamics.OptimalControl.filippov_measurable_selection`: measurable open-loop
  control selection solving `f t (u t) = v t` and `L t (u t) ≤ r t` from pointwise existence.
- `OptimizationDynamics.OptimalControl.exists_filippov_cesari_optimal_control`: existence of an
  attained global minimum over measurable open-loop controls and AC trajectories for Bolza problems
  with continuous data, linear growth, and convex velocity-cost epigraphs.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace OptimizationDynamics
namespace OptimalControl

section FilippovSelection

/-- **Filippov's implicit measurable selection theorem (epigraph form).**
Given a compact Polish Borel control space `U`, a Borel target `E`, a Carathéodory map
`f : ℝ → U → E` (measurable in `t`, continuous in `u`), a Carathéodory cost `L : ℝ → U → ℝ`,
and measurable maps `v : ℝ → E`, `r : ℝ → ℝ` such that pointwise `∃ u, f t u = v t ∧ L t u ≤ r t`,
there exists a measurable control `u : ℝ → U` solving `f t (u t) = v t` and `L t (u t) ≤ r t` for
every `t : ℝ`. -/
@[main_result, folklore]
theorem filippov_measurable_selection
    {U E : Type*} [TopologicalSpace U] [CompactSpace U] [PolishSpace U]
    [MeasurableSpace U] [BorelSpace U]
    [MetricSpace E] [SecondCountableTopology E]
    {f : ℝ → U → E} {L : ℝ → U → ℝ} {v : ℝ → E} {r : ℝ → ℝ}
    (hf_meas : ∀ u, @Measurable ℝ E _ (borel E) (fun t ↦ f t u))
    (hf_cont : ∀ t, Continuous (fun u ↦ f t u))
    (hL_meas : ∀ u, Measurable (fun t ↦ L t u))
    (hL_cont : ∀ t, Continuous (fun u ↦ L t u))
    (hv_meas : @Measurable ℝ E _ (borel E) v)
    (hr_meas : Measurable r)
    (hex : ∀ t : ℝ, ∃ u : U, f t u = v t ∧ L t u ≤ r t) :
    ∃ u : ℝ → U, Measurable u ∧ ∀ t : ℝ, f t (u t) = v t ∧ L t (u t) ≤ r t := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable U
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let M : ℝ → Set U := fun t ↦ {u : U | f t u = v t ∧ L t u ≤ r t}
  have hclosed : ∀ t, IsClosed (M t) := fun t ↦
    (isClosed_eq (hf_cont t) continuous_const).inter (isClosed_le (hL_cont t) continuous_const)
  have hne : ∀ t, (M t).Nonempty := hex
  have hcompact_inter : ∀ {K : Set U}, IsCompact K →
      MeasurableSet {t : ℝ | (M t ∩ K).Nonempty} := by
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    have hKne : Nonempty K := hKne.coe_sort
    have hK_cpt : CompactSpace K := isCompact_iff_compactSpace.mp hK
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
    have heq : {t : ℝ | (M t ∩ K).Nonempty} =
        ⋂ k : ℕ, ⋃ m : ℕ, {t : ℝ | dist (f t (d m : U)) (v t) < 1 / ((k : ℝ) + 1) ∧
          L t (d m : U) < r t + 1 / ((k : ℝ) + 1)} := by
      ext t
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      constructor
      · rintro ⟨u, ⟨hfu, hLu⟩, huK⟩ k
        have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        have hopen1 : IsOpen {w : U | dist (f t w) (v t) < 1 / ((k : ℝ) + 1)} :=
          isOpen_lt ((hf_cont t).dist continuous_const) continuous_const
        have hopen2 : IsOpen {w : U | L t w < r t + 1 / ((k : ℝ) + 1)} :=
          isOpen_lt (hL_cont t) continuous_const
        have hu_mem : (⟨u, huK⟩ : K) ∈
            ((↑) : K → U) ⁻¹' ({w : U | dist (f t w) (v t) < 1 / ((k : ℝ) + 1)} ∩
              {w : U | L t w < r t + 1 / ((k : ℝ) + 1)}) := by
          change dist (f t u) (v t) < 1 / ((k : ℝ) + 1) ∧ L t u < r t + 1 / ((k : ℝ) + 1)
          refine ⟨?_, ?_⟩
          · simpa [hfu] using hk_pos
          · linarith only [hLu, hk_pos]
        obtain ⟨m, hm⟩ := hd.exists_mem_open ((hopen1.inter hopen2).preimage continuous_subtype_val)
          ⟨⟨u, huK⟩, hu_mem⟩
        exact ⟨m, hm⟩
      · intro happrox
        choose m hm using happrox
        obtain ⟨u, huK, φ, hφ, hu_lim⟩ := hK.tendsto_subseq fun k ↦ (d (m k)).2
        have hfu : f t u = v t := by
          have hlim_dist : Tendsto (fun k ↦ dist (f t (d (m (φ k)) : U)) (v t)) atTop
              (𝓝 (dist (f t u) (v t))) :=
            ((hf_cont t).continuousAt.tendsto.comp hu_lim).dist tendsto_const_nhds
          have hzero : Tendsto (fun k ↦ dist (f t (d (m (φ k)) : U)) (v t)) atTop (𝓝 0) := by
            refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hm (φ k)).1.le) ?_
            have hinv : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
                (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
            simpa only [one_div] using hinv
          exact dist_eq_zero.mp (tendsto_nhds_unique hlim_dist hzero)
        have hLu : L t u ≤ r t := by
          have hlim_L : Tendsto (fun k ↦ L t (d (m (φ k)) : U)) atTop (𝓝 (L t u)) :=
            (hL_cont t).continuousAt.tendsto.comp hu_lim
          have hlim_rhs : Tendsto (fun k ↦ r t + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (r t + 0)) := by
            refine tendsto_const_nhds.add ?_
            have hinv : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
                (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
            simpa only [one_div] using hinv
          have hle := le_of_tendsto_of_tendsto hlim_L hlim_rhs
            (Eventually.of_forall fun k ↦ (hm (φ k)).2.le)
          simpa only [add_zero] using hle
        exact ⟨u, ⟨hfu, hLu⟩, huK⟩
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦ ?_
    have hdist_m : Measurable (fun t ↦ dist (f t (d m : U)) (v t)) :=
      (hf_meas (d m : U)).dist hv_meas
    have hm1 : MeasurableSet {t : ℝ | dist (f t (d m : U)) (v t) < 1 / ((k : ℝ) + 1)} :=
      measurableSet_lt hdist_m measurable_const
    have hm2 : MeasurableSet {t : ℝ | L t (d m : U) < r t + 1 / ((k : ℝ) + 1)} :=
      measurableSet_lt (hL_meas (d m : U)) (hr_meas.add_const _)
    exact hm1.inter hm2
  have hEffros : Correspondence.IsEffrosMeasurable M := by
    intro O hO
    obtain ⟨C, hCc, -, hCU, -⟩ := hO.exists_iUnion_isClosed
    have hOeq : {t | (M t ∩ O).Nonempty} = ⋃ n : ℕ, {t | (M t ∩ C n).Nonempty} := by
      ext t
      simp only [mem_ofPred_eq, mem_iUnion, ← nonempty_iUnion, ← inter_iUnion, hCU]
    rw [hOeq]
    exact MeasurableSet.iUnion fun n ↦ hcompact_inter (hCc n).isCompact
  exact Correspondence.exists_measurable_forall_mem hclosed hne hEffros

end FilippovSelection

section FilippovCesariExistence

variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]

/-- Admissible trajectory-control pair on `[a, b]` starting at `x₀` for continuous dynamics
`f : ℝ → E → U → E`. -/
def IsBolzaAdmissiblePair (f : ℝ → E → U → E) (a b : ℝ) (x₀ : E)
    (x : ℝ → E) (u : ℝ → U) : Prop :=
  Measurable u ∧ x a = x₀ ∧ AbsolutelyContinuousOnInterval x a b ∧
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t) (u t)) t

omit [Nonempty U] in
private lemma integrableOn_comp_cont_meas {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {g : ℝ → E → U → Y} {a b B : ℝ} (hab : a ≤ b)
    (hg_cont : Continuous (fun p : (ℝ × E) × U ↦ g p.1.1 p.1.2 p.2))
    {x : ℝ → E} {u : ℝ → U} (hx_cont : ContinuousOn x (Icc a b)) (hu_meas : Measurable u)
    (hbound : ∀ t ∈ Icc a b, ‖g t (x t) (u t)‖ ≤ B) :
    IntegrableOn (fun t ↦ g t (x t) (u t)) (Icc a b) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let xC : C(Icc a b, E) :=
    ⟨fun t : Icc a b ↦ x t, continuousOn_iff_continuous_domRestrict.mp hx_cont⟩
  let xExt : ℝ → E := IccExtend hab xC
  have hxExt_cont : Continuous xExt := Continuous.Icc_extend' xC.continuous
  have hcomp_meas : Measurable (fun t ↦ g t (xExt t) (u t)) :=
    hg_cont.measurable.comp ((measurable_id.prodMk hxExt_cont.measurable).prodMk hu_meas)
  have haesm : AEStronglyMeasurable (fun t ↦ g t (x t) (u t)) (volume.restrict (Icc a b)) := by
    refine hcomp_meas.stronglyMeasurable.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hxt : xExt t = x t := IccExtend_of_mem hab xC ht
    rw [hxt]
  exact (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono' haesm
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hbound t ht)

omit [Nonempty U] in
private lemma state_norm_le_of_linearGrowth
    {f : ℝ → E → U → E} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hf_cont : Continuous (fun p : (ℝ × E) × U ↦ f p.1.1 p.1.2 p.2))
    (hf_growth : ∀ t ∈ Icc a b, ∀ x u, ‖f t x u‖ ≤ C * (1 + ‖x‖))
    {x₀ : E} {x : ℝ → E} {u : ℝ → U}
    (hadm : IsBolzaAdmissiblePair f a b x₀ x u) :
    ∀ t ∈ Icc a b, ‖x t‖ + 1 ≤ (‖x₀‖ + 1) * Real.exp (C * (t - a)) := by
  have hx_cont : ContinuousOn x (Icc a b) := by
    simpa only [uIcc_of_le hab] using hadm.2.2.1.continuousOn
  obtain ⟨Kx, hKx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  have hfx_int : IntegrableOn (fun t ↦ f t (x t) (u t)) (Icc a b) :=
    integrableOn_comp_cont_meas hab hf_cont hx_cont hadm.1 fun t ht ↦
      (hf_growth t ht (x t) (u t)).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hKx t ht)) hC)
  have heq : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, f s (x s) (u s) := fun t ht ↦ by
    simpa only [hadm.2.1] using
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
        hfx_int).mp ⟨hadm.2.2.1, hadm.2.2.2⟩ t ht
  have hgr : ∀ t ∈ Icc a b, ‖x t‖ + 1 ≤ (‖x₀‖ + 1) + ∫ s in a..t, C * (‖x s‖ + 1) := by
    intro t ht
    have hfx_i : IntervalIntegrable (fun s ↦ f s (x s) (u s)) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hfx_int.mono_set (Icc_subset_Icc_right ht.2))
    have hC_i : IntervalIntegrable (fun s ↦ C * (‖x s‖ + 1)) volume a t :=
      ((hx_cont.mono (Icc_subset_Icc_right ht.2)).norm.add continuousOn_const |>.const_mul
        C).intervalIntegrable_of_Icc ht.1
    calc ‖x t‖ + 1
      _ = ‖x₀ + ∫ s in a..t, f s (x s) (u s)‖ + 1 := by rw [heq t ht]
      _ ≤ ‖x₀‖ + ‖∫ s in a..t, f s (x s) (u s)‖ + 1 := by
        linarith [norm_add_le x₀ (∫ s in a..t, f s (x s) (u s))]
      _ ≤ (‖x₀‖ + 1) + ∫ s in a..t, ‖f s (x s) (u s)‖ := by
        linarith [intervalIntegral.norm_integral_le_integral_norm (μ := volume) ht.1
          (f := fun s ↦ f s (x s) (u s))]
      _ ≤ (‖x₀‖ + 1) + ∫ s in a..t, C * (‖x s‖ + 1) := by
        gcongr
        refine intervalIntegral.integral_mono_on ht.1 hfx_i.norm hC_i fun s hs ↦ ?_
        simpa only [add_comm (1 : ℝ)] using hf_growth s ⟨hs.1, hs.2.trans ht.2⟩ (x s) (u s)
  have hcont_add : ContinuousOn (fun t ↦ ‖x t‖ + 1) (Icc a b) :=
    hx_cont.norm.add continuousOn_const
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hcont_add
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hC) hgr
  intro t ht
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - a) C] using hres t ht

omit [CompactSpace U] [BorelSpace U] in
private lemma exists_admissible_pair_of_linearGrowth
    {f : ℝ → E → U → E} {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hf_cont : Continuous (fun p : (ℝ × E) × U ↦ f p.1.1 p.1.2 p.2))
    (hf_growth : ∀ t ∈ Icc a b, ∀ x u, ‖f t x u‖ ≤ C * (1 + ‖x‖))
    (x₀ : E) :
    ∃ (x : ℝ → E) (u : ℝ → U), IsBolzaAdmissiblePair f a b x₀ x u := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let CNN : NNReal := ⟨C, hC⟩
  let F : ℝ → E → Set E := fun t x ↦ {f t x u₀}
  have hne : ∀ t x, (F t x).Nonempty := fun t x ↦ ⟨f t x u₀, rfl⟩
  have hconv : ∀ t x, Convex ℝ (F t x) := fun t x ↦ convex_singleton _
  have hgraph : IsClosed {q : (ℝ × E) × E | q.2 ∈ F q.1.1 q.1.2} := by
    have hf₀ : Continuous (fun p : ℝ × E ↦ f p.1 p.2 u₀) :=
      hf_cont.comp (continuous_id.prodMk continuous_const)
    exact isClosed_eq continuous_snd (hf₀.comp continuous_fst)
  have hbound : ∀ t ∈ Icc a b, ∀ x v, v ∈ F t x → ‖v‖ ≤ (CNN : ℝ) * (1 + ‖x‖) := by
    intro t ht x v hv
    rw [mem_singleton_iff.mp hv]
    exact hf_growth t ht x u₀
  obtain ⟨γ, hγa, -, hAC, hder⟩ :=
    ODE.exists_nonautonomous_differential_inclusion_solution hne hconv hgraph hab hbound x₀
  refine ⟨γ, fun _ ↦ u₀, measurable_const, hγa, hAC, ?_⟩
  filter_upwards [hder] with t ⟨v, hd, hv⟩
  rwa [mem_singleton_iff.mp hv] at hd

private lemma lipschitz_uniform_subseq {Y : Type*} [NormedAddCommGroup Y] [ProperSpace Y]
    {a b : ℝ} (hab : a < b) {M : NNReal} {y₀ : Y} {γn : ℕ → ℝ → Y}
    (hLip : ∀ n, LipschitzWith M (γn n)) (ha : ∀ n, γn n a = y₀) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → Y), StrictMono φ ∧ LipschitzWith M γ ∧ γ a = y₀ ∧
      TendstoUniformlyOn (fun n ↦ γn (φ n)) γ atTop (Icc a b) := by
  let f : ℕ → C(Icc a b, Y) := fun n ↦
    ⟨fun t ↦ γn n t, (hLip n).continuous.comp continuous_subtype_val⟩
  have hmem (n : ℕ) (t : Icc a b) : f n t ∈ closedBall y₀ ((M : ℝ) * (b - a)) := by
    apply mem_closedBall.mpr
    change dist (γn n t) y₀ ≤ _
    rw [← ha n]
    refine ((hLip n).dist_le_mul t a).trans (mul_le_mul_of_nonneg_left ?_ M.coe_nonneg)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr t.2.1)]
    linarith [t.2.2]
  have heq : Equicontinuous (fun n ↦ ⇑(f n)) := by
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / ((M : ℝ) + 1), by positivity, fun u hut n ↦ ?_⟩
    have hsmall : dist (t : ℝ) u < ε / ((M : ℝ) + 1) := by
      simpa only [Subtype.dist_eq, dist_comm] using hut
    calc dist (f n t) (f n u)
      _ ≤ (M : ℝ) * dist (t : ℝ) u := (hLip n).dist_le_mul t u
      _ ≤ ((M : ℝ) + 1) * dist (t : ℝ) u := by gcongr; linarith
      _ < ((M : ℝ) + 1) * (ε / ((M : ℝ) + 1)) := mul_lt_mul_of_pos_left hsmall (by positivity)
      _ = ε := by field_simp
  have hc := ContinuousMap.isCompact_closure_range_of_equicontinuous
    (isCompact_closedBall y₀ ((M : ℝ) * (b - a))) heq hmem
  obtain ⟨g, _, φ, hφ, hlim⟩ := hc.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  have hpt (t : Icc a b) : Tendsto (fun n ↦ f (φ n) t) atTop (𝓝 (g t)) :=
    (continuous_eval_const t).continuousAt.tendsto.comp hlim
  have hg : LipschitzWith M g := LipschitzWith.of_dist_le_mul fun s t ↦
    le_of_tendsto ((hpt s).dist (hpt t)) (.of_forall fun n ↦ (hLip (φ n)).dist_le_mul s t)
  let γ := IccExtend hab.le g
  have hγ : LipschitzWith M γ := by
    simpa only [γ, IccExtend, mul_one, Function.comp_def] using
      hg.comp (LipschitzWith.projIcc hab.le)
  have hγa : γ a = y₀ := by
    dsimp only [γ]
    rw [IccExtend_of_mem hab.le g (left_mem_Icc.mpr hab.le)]
    apply tendsto_nhds_unique (hpt ⟨a, left_mem_Icc.mpr hab.le⟩)
    exact tendsto_const_nhds.congr fun n ↦ (ha (φ n)).symm
  refine ⟨φ, γ, hφ, hγ, hγa, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
  have hd := (ContinuousMap.dist_apply_le_dist (f := f (φ n)) (g := g) ⟨t, ht⟩).trans_lt (hN n hn)
  rw [dist_comm] at hd
  simpa only [γ, IccExtend_of_mem hab.le g ht, f, ContinuousMap.coe_mk] using hd

omit [MeasurableSpace U] [BorelSpace U] in
private lemma slope_mem_cesariSet {f : ℝ → E → U → E} {L : ℝ → E → U → ℝ}
    {a b R M_B : ℝ}
    (hf_cont : Continuous (fun p : (ℝ × E) × U ↦ f p.1.1 p.1.2 p.2))
    (hL_cont : Continuous (fun p : (ℝ × E) × U ↦ L p.1.1 p.1.2 p.2))
    (hQ_conv : ∀ t ∈ Icc a b, ∀ x : E,
      Convex ℝ {q : E × ℝ | ∃ u : U, q.1 = f t x u ∧ L t x u ≤ q.2})
    (hQ_bound : ∀ t ∈ Icc a b, ∀ x ∈ closedBall (0 : E) R, ∀ u : U, L t x u ≤ M_B)
    {x_seq : ℕ → ℝ → E} {z_seq : ℕ → ℝ → ℝ} {u_seq : ℕ → ℝ → U}
    (hx_norm : ∀ n, ∀ t ∈ Icc a b, ‖x_seq n t‖ ≤ R)
    (hvel_int : ∀ n, IntegrableOn (fun r ↦ (f r (x_seq n r) (u_seq n r),
      L r (x_seq n r) (u_seq n r))) (Icc a b))
    (hdiff_x : ∀ n s t, s ∈ Icc a b → t ∈ Icc a b →
      x_seq n t - x_seq n s = ∫ r in s..t, f r (x_seq n r) (u_seq n r))
    (hdiff_z : ∀ n s t, s ∈ Icc a b → t ∈ Icc a b →
      z_seq n t - z_seq n s = ∫ r in s..t, L r (x_seq n r) (u_seq n r))
    {y : ℝ → E × ℝ} {M : NNReal}
    {φ : ℕ → ℕ}
    (hunif : TendstoUniformlyOn (fun n r ↦ (x_seq (φ n) r, z_seq (φ n) r)) y atTop (Icc a b))
    (hLip : LipschitzWith M y)
    {t : ℝ} {w : E × ℝ} (ht : t ∈ Icc a b) (htb : t ≠ b) (hd : HasDerivAt y w t) :
    ∃ u : U, w.1 = f t (y t).1 u ∧ L t (y t).1 u ≤ w.2 := by
  let Q : Set (E × ℝ) :=
    {q : E × ℝ | ∃ u : U, q.1 = f t (y t).1 u ∧ L t (y t).1 u ≤ q.2 ∧ q.2 ≤ M_B}
  have hy_norm : ‖(y t).1‖ ≤ R := by
    have ht_lim : Tendsto (fun n ↦ x_seq (φ n) t) atTop (𝓝 (y t).1) :=
      continuous_fst.continuousAt.tendsto.comp (hunif.tendsto_at ht)
    have hmem : (y t).1 ∈ closedBall (0 : E) R :=
      isClosed_closedBall.mem_of_tendsto ht_lim (Eventually.of_forall fun n ↦
        mem_closedBall.mpr (by simpa [dist_zero_right] using hx_norm (φ n) t ht))
    simpa only [mem_closedBall, dist_zero_right] using hmem
  have hQ_ne : Q.Nonempty := by
    obtain ⟨u₀⟩ := ‹Nonempty U›
    exact ⟨(f t (y t).1 u₀, L t (y t).1 u₀), u₀, rfl, le_rfl,
      hQ_bound t ht _ (by simpa [mem_closedBall, dist_zero_right] using hy_norm) u₀⟩
  have hQ_cvx : Convex ℝ Q := by
    have hhalf : Convex ℝ {q : E × ℝ | q.2 ≤ M_B} := fun p hp q hq α β hα hβ hsum ↦ by
      have hp' : p.2 ≤ M_B := hp
      have hq' : q.2 ≤ M_B := hq
      change α * p.2 + β * q.2 ≤ M_B
      have h1 : α * p.2 ≤ α * M_B := mul_le_mul_of_nonneg_left hp' hα
      have h2 : β * q.2 ≤ β * M_B := mul_le_mul_of_nonneg_left hq' hβ
      calc α * p.2 + β * q.2 ≤ α * M_B + β * M_B := add_le_add h1 h2
        _ = (α + β) * M_B := (add_mul α β M_B).symm
        _ = M_B := by rw [hsum, one_mul]
    convert (hQ_conv t ht (y t).1).inter hhalf using 1
    ext q
    simp only [Q, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨u, h1, h2, h3⟩ ↦ ⟨⟨u, h1, h2⟩, h3⟩, fun ⟨⟨u, h1, h2⟩, h3⟩ ↦ ⟨u, h1, h2, h3⟩⟩
  have hQ_cl : IsClosed Q := by
    have hsub : IsClosed {p : U × (E × ℝ) |
        p.2.1 = f t (y t).1 p.1 ∧ L t (y t).1 p.1 ≤ p.2.2 ∧ p.2.2 ≤ M_B} := by
      have hf_t : Continuous (fun u : U ↦ f t (y t).1 u) :=
        hf_cont.comp ((continuous_const (y := (t, (y t).1))).prodMk continuous_id)
      have hL_t : Continuous (fun u : U ↦ L t (y t).1 u) :=
        hL_cont.comp ((continuous_const (y := (t, (y t).1))).prodMk continuous_id)
      exact (isClosed_eq (continuous_fst.comp continuous_snd) (hf_t.comp continuous_fst)).inter
        ((isClosed_le (hL_t.comp continuous_fst) (continuous_snd.comp continuous_snd)).inter
          (isClosed_le (continuous_snd.comp continuous_snd) continuous_const))
    have hmap := isClosedMap_snd_of_compactSpace (X := U) (Y := E × ℝ) _ hsub
    convert hmap using 1
    ext q
    simp [Q]
  suffices hwQ : w ∈ Q by
    rcases hwQ with ⟨u, hu1, hu2, _⟩
    exact ⟨u, hu1, hu2⟩
  rw [hQ_cl.mem_iff_infDist_zero hQ_ne]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) infDist_nonneg
  rw [zero_add]
  let K : Set ((ℝ × E) × U) := (Icc a b ×ˢ closedBall (0 : E) R) ×ˢ (univ : Set U)
  have hKc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : E) R)).prod isCompact_univ
  have hFL_cont : Continuous (fun p : (ℝ × E) × U ↦ (f p.1.1 p.1.2 p.2, L p.1.1 p.1.2 p.2)) :=
    hf_cont.prodMk hL_cont
  have huc := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous hFL_cont.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ_pos, hδ⟩ := huc
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 (b - t) :=
    Ioo_mem_nhdsGT (sub_pos.mpr (ht.2.lt_of_ne htb))
  have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 ((δ / 2) / ((M : ℝ) + 1)) :=
    Ioo_mem_nhdsGT (by positivity)
  have h3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (h⁻¹ • (y (t + h) - y t)) w < ε / 2 :=
    (hd.tendsto_slope_zero_right.eventually (Metric.ball_mem_nhds w (half_pos hε))).mono
      fun _ hh ↦ Metric.mem_ball.mp hh
  obtain ⟨h, hh1, hh2, hslope⟩ := (h1.and (h2.and h3)).exists
  have hh_pos : 0 < h := hh1.1
  have hth : t + h ∈ Icc a b := ⟨by linarith [ht.1], by linarith [hh1.2]⟩
  have hsub_icc : Icc t (t + h) ⊆ Icc a b := Icc_subset_Icc ht.1 hth.2
  have havg_lim : Tendsto
      (fun n ↦ h⁻¹ • ∫ r in t..(t + h),
        (f r (x_seq (φ n) r) (u_seq (φ n) r), L r (x_seq (φ n) r) (u_seq (φ n) r)))
      atTop (𝓝 (h⁻¹ • (y (t + h) - y t))) := by
    have heq_int : ∀ n, ∫ r in t..(t + h),
        (f r (x_seq (φ n) r) (u_seq (φ n) r), L r (x_seq (φ n) r) (u_seq (φ n) r)) =
        (x_seq (φ n) (t + h), z_seq (φ n) (t + h)) - (x_seq (φ n) t, z_seq (φ n) t) := by
      intro n
      have hvi : IntervalIntegrable (fun r ↦
          (f r (x_seq (φ n) r) (u_seq (φ n) r), L r (x_seq (φ n) r) (u_seq (φ n) r)))
          volume t (t + h) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : t ≤ t + h)).mpr
          ((hvel_int (φ n)).mono_set hsub_icc)
      have h1_eq := ((ContinuousLinearMap.fst ℝ E ℝ).intervalIntegral_comp_comm hvi).symm
      have h2_eq := ((ContinuousLinearMap.snd ℝ E ℝ).intervalIntegral_comp_comm hvi).symm
      ext
      · exact h1_eq.trans (hdiff_x (φ n) t (t + h) ht hth).symm
      · exact h2_eq.trans (hdiff_z (φ n) t (t + h) ht hth).symm
    simp_rw [heq_int]
    exact ((hunif.tendsto_at hth).sub (hunif.tendsto_at ht)).const_smul h⁻¹
  have hlim_mem : h⁻¹ • (y (t + h) - y t) ∈ closure (thickening (ε / 2) Q) := by
    refine isClosed_closure.mem_of_tendsto havg_lim ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (min (δ / 2) 1)
      (lt_min (half_pos hδ_pos) one_pos)] with n hn
    have hzero : volume (Ioc t (t + h)) ≠ 0 := by
      rw [Real.volume_Ioc, add_sub_cancel_left]
      exact (ENNReal.ofReal_pos.mpr hh_pos).ne'
    have htop : volume (Ioc t (t + h)) ≠ ⊤ := measure_Ioc_lt_top.ne
    have hvel : ∀ᵐ r ∂volume.restrict (Ioc t (t + h)),
        (f r (x_seq (φ n) r) (u_seq (φ n) r), L r (x_seq (φ n) r) (u_seq (φ n) r)) ∈
          thickening (ε / 2) Q := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hrI : r ∈ Icc a b := ⟨ht.1.trans hr.1.le, hr.2.trans hth.2⟩
      have hrt : dist r t ≤ h := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1.le)]
        linarith [hr.2]
      have hrt_lt : dist r t < δ / 2 := by
        have hM : (M : ℝ) ≤ M + 1 := by linarith
        have h1M : 1 * dist r t ≤ ((M : ℝ) + 1) * h :=
          mul_le_mul (by linarith [M.coe_nonneg]) hrt dist_nonneg (by positivity)
        have hhh := hh2.2
        have hmul : ((M : ℝ) + 1) * h < δ / 2 := by
          calc ((M : ℝ) + 1) * h < ((M : ℝ) + 1) * ((δ / 2) / ((M : ℝ) + 1)) :=
              mul_lt_mul_of_pos_left hhh (by positivity)
            _ = δ / 2 := by field_simp
        linarith
      have hy_rt : dist (y r).1 (y t).1 < δ / 2 := by
        have hM : (M : ℝ) ≤ M + 1 := by linarith
        have hdy : dist (y r).1 (y t).1 ≤ dist (y r) (y t) := by
          rw [dist_eq_norm, dist_eq_norm, Prod.norm_def]
          exact le_max_left _ _
        have hcalc : dist (y r) (y t) < δ / 2 := by
          calc dist (y r) (y t)
            _ ≤ (M : ℝ) * dist r t := hLip.dist_le_mul r t
            _ ≤ ((M : ℝ) + 1) * h := mul_le_mul hM hrt dist_nonneg (by positivity)
            _ < ((M : ℝ) + 1) * ((δ / 2) / ((M : ℝ) + 1)) :=
              mul_lt_mul_of_pos_left hh2.2 (by positivity)
            _ = δ / 2 := by field_simp
        linarith
      have hx_yr : dist (x_seq (φ n) r) (y r).1 < δ / 2 := by
        have hdn : dist (y r) (x_seq (φ n) r, z_seq (φ n) r) < min (δ / 2) 1 := hn r hrI
        have hfst : dist (x_seq (φ n) r) (y r).1 ≤ dist (x_seq (φ n) r, z_seq (φ n) r) (y r) := by
          rw [dist_eq_norm, dist_eq_norm, Prod.norm_def]
          exact le_max_left _ _
        rw [dist_comm] at hdn
        exact hfst.trans_lt (hdn.trans_le (min_le_left _ _))
      have hx_yt : dist (x_seq (φ n) r) (y t).1 < δ :=
        (dist_triangle _ (y r).1 _).trans_lt (by linarith)
      have hpK : ((r, x_seq (φ n) r), u_seq (φ n) r) ∈ K :=
        ⟨⟨hrI, by simpa [mem_closedBall, dist_zero_right] using hx_norm (φ n) r hrI⟩, mem_univ _⟩
      have hqK : ((t, (y t).1), u_seq (φ n) r) ∈ K :=
        ⟨⟨ht, by simpa [mem_closedBall, dist_zero_right] using hy_norm⟩, mem_univ _⟩
      have hdist_pt :
          dist ((r, x_seq (φ n) r), u_seq (φ n) r) ((t, (y t).1), u_seq (φ n) r) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, by simp [hδ_pos]⟩
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hrt_lt.trans (half_lt_self hδ_pos), hx_yt⟩
      have hclose := hδ _ hpK _ hqK hdist_pt
      refine mem_thickening_iff.mpr ⟨(f t (y t).1 (u_seq (φ n) r), L t (y t).1 (u_seq (φ n) r)),
        ?_, hclose⟩
      exact ⟨u_seq (φ n) r, rfl, le_rfl,
        hQ_bound t ht _ (by simpa [mem_closedBall, dist_zero_right] using hy_norm) _⟩
    have havg := (hQ_cvx.thickening (ε / 2)).set_average_mem_closure hzero htop hvel
      (((hvel_int (φ n)).mono_set hsub_icc).mono_set Ioc_subset_Icc_self)
    have heq :
        (⨍ r in Ioc t (t + h),
          (f r (x_seq (φ n) r) (u_seq (φ n) r), L r (x_seq (φ n) r) (u_seq (φ n) r)) ∂volume) =
        h⁻¹ • ∫ r in t..(t + h),
          (f r (x_seq (φ n) r) (u_seq (φ n) r), L r (x_seq (φ n) r) (u_seq (φ n) r)) := by
      rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith : t ≤ t + h),
        add_sub_cancel_left, intervalIntegral.integral_of_le (by linarith : t ≤ t + h)]
    rwa [← heq]
  have hdist : infDist (h⁻¹ • (y (t + h) - y t)) Q ≤ ε / 2 := by
    rw [infDist]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le <| mem_cthickening_iff.mp <|
      closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening hlim_mem
  have hdist' : infDist w Q ≤ infDist (h⁻¹ • (y (t + h) - y t)) Q +
      dist w (h⁻¹ • (y (t + h) - y t)) := infDist_le_infDist_add_dist
  rw [dist_comm] at hdist'
  linarith

/-- **Filippov–Cesari Existence Theorem.**
Let `f : ℝ → E → U → E`, `L : ℝ → E → U → ℝ`, and `Φ : E → ℝ` be continuous on a finite-dimensional
real Hilbert state space `E` and compact metric Borel control space `U` over `[a, b]` (`a < b`).
If `f` and `L` satisfy uniform linear growth in `x` on `[a, b]` and the extended velocity-cost
epigraph `{(f(t, x, u), r) | u ∈ U, L(t, x, u) ≤ r}` is convex for all `(t, x)` with `t ∈ [a, b]`,
then there exists an admissible measurable open-loop control `u*` and AC trajectory `x*` starting
at `x₀` that attains the global minimum of the Bolza cost `Φ(x b) + ∫ t in a..b, L t (x t) (u t)`
over all admissible pairs `(x, u)`. -/
@[main_result, folklore]
theorem exists_filippov_cesari_optimal_control
    {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ) (Φ : E → ℝ)
    {a b : ℝ} (hab : a < b) (x₀ : E) {C : ℝ} (hC : 0 ≤ C)
    (hf_cont : Continuous (fun p : (ℝ × E) × U ↦ f p.1.1 p.1.2 p.2))
    (hL_cont : Continuous (fun p : (ℝ × E) × U ↦ L p.1.1 p.1.2 p.2))
    (hΦ_cont : Continuous Φ)
    (hf_growth : ∀ t ∈ Icc a b, ∀ x u, ‖f t x u‖ ≤ C * (1 + ‖x‖))
    (hL_growth : ∀ t ∈ Icc a b, ∀ x u, |L t x u| ≤ C * (1 + ‖x‖))
    (hQ_conv : ∀ t ∈ Icc a b, ∀ x : E,
      Convex ℝ {q : E × ℝ | ∃ u : U, q.1 = f t x u ∧ L t x u ≤ q.2}) :
    ∃ (x_opt : ℝ → E) (u_opt : ℝ → U),
      IsBolzaAdmissiblePair f a b x₀ x_opt u_opt ∧
      ∀ (x : ℝ → E) (u : ℝ → U), IsBolzaAdmissiblePair f a b x₀ x u →
        bolzaCost L Φ a b x_opt u_opt ≤ bolzaCost L Φ a b x u := by
  classical
  let R : ℝ := (‖x₀‖ + 1) * Real.exp (C * (b - a))
  have hR_nn : 0 ≤ R := by positivity
  let M_B : ℝ := C * (1 + R)
  have hMB_nn : 0 ≤ M_B := by positivity
  let M_nn : NNReal := ⟨M_B, hMB_nn⟩
  have hbound_x : ∀ (x : ℝ → E) (u : ℝ → U), IsBolzaAdmissiblePair f a b x₀ x u →
      ∀ t ∈ Icc a b, ‖x t‖ ≤ R := by
    intro x u hadm t ht
    have hst := state_norm_le_of_linearGrowth hab.le hC hf_cont hf_growth hadm t ht
    have hexp : Real.exp (C * (t - a)) ≤ Real.exp (C * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hC)
    nlinarith [norm_nonneg x₀]
  have hf_bound_adm : ∀ (x : ℝ → E) (u : ℝ → U), IsBolzaAdmissiblePair f a b x₀ x u →
      ∀ t ∈ Icc a b, ‖f t (x t) (u t)‖ ≤ M_B := fun x u hadm t ht ↦
    (hf_growth t ht (x t) (u t)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hbound_x x u hadm t ht)) hC)
  have hL_bound_adm : ∀ (x : ℝ → E) (u : ℝ → U), IsBolzaAdmissiblePair f a b x₀ x u →
      ∀ t ∈ Icc a b, |L t (x t) (u t)| ≤ M_B := fun x u hadm t ht ↦
    (hL_growth t ht (x t) (u t)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hbound_x x u hadm t ht)) hC)
  let costs : Set ℝ := {r | ∃ (x : ℝ → E) (u : ℝ → U),
    IsBolzaAdmissiblePair f a b x₀ x u ∧ bolzaCost L Φ a b x u = r}
  have hcosts_ne : costs.Nonempty := by
    obtain ⟨x_init, u_init, hadm⟩ :=
      exists_admissible_pair_of_linearGrowth hab hC hf_cont hf_growth x₀
    exact ⟨bolzaCost L Φ a b x_init u_init, x_init, u_init, hadm, rfl⟩
  have hcosts_bdd : BddBelow costs := by
    obtain ⟨MΦ, hMΦ⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
      hΦ_cont.continuousOn
    refine ⟨-MΦ - M_B * (b - a), ?_⟩
    rintro r ⟨x, u, hadm, rfl⟩
    have hx_cont : ContinuousOn x (Icc a b) := by
      simpa only [uIcc_of_le hab.le] using hadm.2.2.1.continuousOn
    have hL_int : IntegrableOn (fun t ↦ L t (x t) (u t)) (Icc a b) :=
      integrableOn_comp_cont_meas hab.le hL_cont hx_cont hadm.1 (hL_bound_adm x u hadm)
    have hΦ_lo : -MΦ ≤ Φ (x b) := by
      have hxb := hMΦ (x b) (by
        simpa only [mem_closedBall, dist_zero_right] using
          hbound_x x u hadm b (right_mem_Icc.mpr hab.le))
      rw [Real.norm_eq_abs] at hxb
      linarith [neg_abs_le (Φ (x b))]
    have hL_lo : -(M_B * (b - a)) ≤ ∫ t in a..b, L t (x t) (u t) := by
      have hnorm : |∫ t in a..b, L t (x t) (u t)| ≤ M_B * (b - a) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun t ↦ L t (x t) (u t)) (a := a) (b := b) (C := M_B) fun t ht ↦ by
            have htIcc : t ∈ Icc a b := Ioc_subset_Icc_self (uIoc_of_le hab.le ▸ ht)
            rw [Real.norm_eq_abs]
            exact hL_bound_adm x u hadm t htIcc
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_pos.mpr hab).le] using h
      linarith [neg_abs_le (∫ t in a..b, L t (x t) (u t))]
    dsimp [bolzaCost]
    linarith
  let J_inf : ℝ := sInf costs
  have hseq : ∀ n : ℕ, ∃ (x : ℝ → E) (u : ℝ → U),
      IsBolzaAdmissiblePair f a b x₀ x u ∧ bolzaCost L Φ a b x u < J_inf + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt := exists_lt_of_csInf_lt hcosts_ne
      (lt_add_of_pos_right J_inf (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    rcases hlt with ⟨r, ⟨x, u, hadm, rfl⟩, hr⟩
    exact ⟨x, u, hadm, hr⟩
  choose x_seq u_seq hadm_seq hcost_seq using hseq
  let z_seq : ℕ → ℝ → ℝ := fun n t ↦ ∫ s in a..t, L s (x_seq n s) (u_seq n s)
  have hx_cont_seq : ∀ n, ContinuousOn (x_seq n) (Icc a b) := fun n ↦ by
    simpa only [uIcc_of_le hab.le] using (hadm_seq n).2.2.1.continuousOn
  have hvel_int : ∀ n, IntegrableOn (fun r ↦ (f r (x_seq n r) (u_seq n r),
      L r (x_seq n r) (u_seq n r))) (Icc a b) := fun n ↦
    integrableOn_comp_cont_meas (g := fun r x u ↦ (f r x u, L r x u))
      hab.le (hf_cont.prodMk hL_cont) (hx_cont_seq n) (hadm_seq n).1
      fun t ht ↦ by
        rw [Prod.norm_def]
        exact max_le (hf_bound_adm _ _ (hadm_seq n) t ht) (hL_bound_adm _ _ (hadm_seq n) t ht)
  have hdiff_x : ∀ n s t, s ∈ Icc a b → t ∈ Icc a b →
      x_seq n t - x_seq n s = ∫ r in s..t, f r (x_seq n r) (u_seq n r) := by
    intro n s t hs ht
    have hfst : IntegrableOn (fun r ↦ f r (x_seq n r) (u_seq n r)) (Icc a b) :=
      (ContinuousLinearMap.fst ℝ E ℝ).integrable_comp (hvel_int n)
    have hxs := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab.le hfst).mp ⟨(hadm_seq n).2.2.1, (hadm_seq n).2.2.2⟩ s hs
    have hxt := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hab.le hfst).mp ⟨(hadm_seq n).2.2.1, (hadm_seq n).2.2.2⟩ t ht
    have hfi := intervalIntegrable_iff_integrableOn_Icc_of_le hab.le |>.mpr hfst
    have h1 := hfi.mono_set (uIcc_subset_uIcc left_mem_uIcc (by simpa [uIcc_of_le hab.le] using hs))
    have h2 := hfi.mono_set (uIcc_subset_uIcc left_mem_uIcc (by simpa [uIcc_of_le hab.le] using ht))
    rw [hxt, hxs, add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left h2 h1]
  have hdiff_z : ∀ n s t, s ∈ Icc a b → t ∈ Icc a b →
      z_seq n t - z_seq n s = ∫ r in s..t, L r (x_seq n r) (u_seq n r) := by
    intro n s t hs ht
    have hsnd : IntegrableOn (fun r ↦ L r (x_seq n r) (u_seq n r)) (Icc a b) :=
      (ContinuousLinearMap.snd ℝ E ℝ).integrable_comp (hvel_int n)
    have hfi := intervalIntegrable_iff_integrableOn_Icc_of_le hab.le |>.mpr hsnd
    have h1 := hfi.mono_set (uIcc_subset_uIcc left_mem_uIcc (by simpa [uIcc_of_le hab.le] using hs))
    have h2 := hfi.mono_set (uIcc_subset_uIcc left_mem_uIcc (by simpa [uIcc_of_le hab.le] using ht))
    dsimp only [z_seq]
    exact intervalIntegral.integral_interval_sub_left h2 h1
  have hIcc_lip : ∀ n, LipschitzOnWith M_nn (fun t ↦ (x_seq n t, z_seq n t)) (Icc a b) := by
    intro n
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, dist_comm s t]
      exact this t ht s hs (le_of_not_ge hst)
    rw [dist_eq_norm, Prod.norm_def, Real.dist_eq, abs_sub_comm s t,
      abs_of_nonneg (sub_nonneg.mpr hst)]
    have h1 : ‖x_seq n s - x_seq n t‖ ≤ M_B * (t - s) := by
      rw [norm_sub_rev, hdiff_x n s t hs ht]
      have h_norm : ∀ r ∈ uIoc s t, ‖f r (x_seq n r) (u_seq n r)‖ ≤ M_B := fun r hr ↦
        hf_bound_adm _ _ (hadm_seq n) r
          (Icc_subset_Icc hs.1 ht.2 (Ioc_subset_Icc_self (uIoc_of_le hst ▸ hr)))
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using
        intervalIntegral.norm_integral_le_of_norm_le_const h_norm
    have h2 : ‖z_seq n s - z_seq n t‖ ≤ M_B * (t - s) := by
      rw [norm_sub_rev, hdiff_z n s t hs ht]
      have h_norm : ∀ r ∈ uIoc s t, ‖L r (x_seq n r) (u_seq n r)‖ ≤ M_B := fun r hr ↦ by
        rw [Real.norm_eq_abs]
        exact hL_bound_adm _ _ (hadm_seq n) r
          (Icc_subset_Icc hs.1 ht.2 (Ioc_subset_Icc_self (uIoc_of_le hst ▸ hr)))
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using
        intervalIntegral.norm_integral_le_of_norm_le_const h_norm
    change max ‖x_seq n s - x_seq n t‖ ‖z_seq n s - z_seq n t‖ ≤ M_B * (t - s)
    exact max_le h1 h2
  let yC : ℕ → C(Icc a b, E × ℝ) := fun n ↦
    ⟨fun t : Icc a b ↦ (x_seq n t, z_seq n t),
      continuousOn_iff_continuous_domRestrict.mp (hIcc_lip n).continuousOn⟩
  let y_ext : ℕ → ℝ → E × ℝ := fun n ↦ IccExtend hab.le (yC n)
  have hLip_seq : ∀ n, LipschitzWith M_nn (y_ext n) := fun n ↦ by
    change LipschitzWith M_nn
      (fun t ↦ (Icc a b).domRestrict (fun s ↦ (x_seq n s, z_seq n s)) (projIcc a b hab.le t))
    simpa only [mul_one, Function.comp_def] using
      (hIcc_lip n).to_restrict.comp (LipschitzWith.projIcc hab.le)
  have hy_a : ∀ n, y_ext n a = (x₀, 0) := fun n ↦ by
    dsimp only [y_ext]
    rw [IccExtend_of_mem hab.le (yC n) (left_mem_Icc.mpr hab.le)]
    ext
    · exact (hadm_seq n).2.1
    · dsimp only [yC, ContinuousMap.coe_mk, z_seq]
      exact intervalIntegral.integral_same
  obtain ⟨φ, y, hφ, hy_Lip, hy_init, hunif⟩ :=
    lipschitz_uniform_subseq (Y := E × ℝ) hab hLip_seq hy_a
  have hunif_orig : TendstoUniformlyOn (fun n r ↦ (x_seq (φ n) r, z_seq (φ n) r)) y atTop
      (Icc a b) :=
    hunif.congr (Eventually.of_forall fun n r hr ↦ IccExtend_of_mem hab.le (yC (φ n)) hr)
  let x_lim : ℝ → E := fun t ↦ (y t).1
  let z_lim : ℝ → ℝ := fun t ↦ (y t).2
  have hbad_null : volume.restrict (Icc a b)
      {t : ℝ | ¬ (t ≠ b ∧ DifferentiableAt ℝ y t)} = 0 := by
    have hdiff_ae : ∀ᵐ t : ℝ, DifferentiableAt ℝ y t := hy_Lip.ae_differentiableAt
    have hneb_ae : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
    have hcomb : ∀ᵐ t ∂volume.restrict (Icc a b), t ≠ b ∧ DifferentiableAt ℝ y t :=
      ae_restrict_of_ae (hneb_ae.and hdiff_ae)
    simpa only [ae_iff, not_and] using hcomb
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hbad_null
  let S : Set ℝ := Icc a b \ N
  have hS_meas : MeasurableSet S := measurableSet_Icc.diff hN_meas
  have hS_ae : ∀ᵐ t ∂volume.restrict (Icc a b), t ∈ S := by
    have hN_ae : ∀ᵐ t ∂volume.restrict (Icc a b), t ∉ N := by
      rw [ae_iff]
      simpa only [Classical.not_not, Set.ofPred_mem_eq] using hN_null
    filter_upwards [ae_restrict_mem measurableSet_Icc, hN_ae] with t ht hn
    exact ⟨ht, hn⟩
  have hx_Lip : LipschitzWith M_nn x_lim :=
    by simpa only [one_mul, Function.comp_def] using
      (LipschitzWith.prod_fst (α := E) (β := ℝ)).comp hy_Lip
  have hz_Lip : LipschitzWith M_nn z_lim :=
    by simpa only [one_mul, Function.comp_def] using
      (LipschitzWith.prod_snd (α := E) (β := ℝ)).comp hy_Lip
  have hx_init : x_lim a = x₀ := congrArg Prod.fst hy_init
  have hz_init : z_lim a = 0 := congrArg Prod.snd hy_init
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let f_cur : ℝ → U → E := fun t u ↦ f t (x_lim t) u
  let L_cur : ℝ → U → ℝ := fun t u ↦ L t (x_lim t) u
  have hf_cur_meas : ∀ u : U, @Measurable ℝ E _ (borel E) (fun t ↦ f_cur t u) := fun u ↦
    (hf_cont.comp ((continuous_id.prodMk hx_Lip.continuous).prodMk continuous_const)).measurable
  have hf_cur_cont : ∀ t : ℝ, Continuous (fun u ↦ f_cur t u) := fun t ↦
    hf_cont.comp ((continuous_const (y := (t, x_lim t))).prodMk continuous_id)
  have hL_cur_meas : ∀ u : U, Measurable (fun t ↦ L_cur t u) := fun u ↦
    (hL_cont.comp ((continuous_id.prodMk hx_Lip.continuous).prodMk continuous_const)).measurable
  have hL_cur_cont : ∀ t : ℝ, Continuous (fun u ↦ L_cur t u) := fun t ↦
    hL_cont.comp ((continuous_const (y := (t, x_lim t))).prodMk continuous_id)
  let v₁ : ℝ → E := fun t ↦ if t ∈ S then deriv x_lim t else f_cur t u₀
  let v₂ : ℝ → ℝ := fun t ↦ if t ∈ S then deriv z_lim t else L_cur t u₀
  have hv₁_meas : @Measurable ℝ E _ (borel E) v₁ :=
    Measurable.ite hS_meas (measurable_deriv x_lim) (hf_cur_meas u₀)
  have hv₂_meas : Measurable v₂ :=
    Measurable.ite hS_meas (measurable_deriv z_lim) (hL_cur_meas u₀)
  have hex_sel : ∀ t : ℝ, ∃ u : U, f_cur t u = v₁ t ∧ L_cur t u ≤ v₂ t := by
    intro t
    by_cases htS : t ∈ S
    · have htIcc : t ∈ Icc a b := htS.1
      have hgood : t ≠ b ∧ DifferentiableAt ℝ y t := by
        by_contra hbad
        exact htS.2 (hN_sub hbad)
      have hdy := hgood.2.hasDerivAt
      have hdx : HasDerivAt x_lim (deriv y t).1 t :=
        (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t hdy
      have hdz : HasDerivAt z_lim (deriv y t).2 t :=
        (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t hdy
      obtain ⟨u, hfu, hLu⟩ := slope_mem_cesariSet hf_cont hL_cont hQ_conv
        (fun r hr x hx u ↦ by
          have hxr : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hx
          exact (le_abs_self _).trans ((hL_growth r hr x u).trans
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl hxr) hC)))
        (fun n ↦ hbound_x _ _ (hadm_seq n)) hvel_int hdiff_x hdiff_z hunif_orig hy_Lip
        htIcc hgood.1 hdy
      refine ⟨u, ?_, ?_⟩
      · simpa only [v₁, htS, ↓reduceIte, f_cur, x_lim, hdx.deriv] using hfu.symm
      · simpa only [v₂, htS, ↓reduceIte, L_cur, x_lim, hdz.deriv] using hLu
    · exact ⟨u₀, by simp [v₁, htS], by simp [v₂, htS]⟩
  obtain ⟨u_opt, hu_meas, hu_spec⟩ :=
    filippov_measurable_selection hf_cur_meas hf_cur_cont hL_cur_meas hL_cur_cont
      hv₁_meas hv₂_meas hex_sel
  have hadm_opt : IsBolzaAdmissiblePair f a b x₀ x_lim u_opt := by
    refine ⟨hu_meas, hx_init, hx_Lip.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
    filter_upwards [hS_ae] with t htS
    have hgood : t ≠ b ∧ DifferentiableAt ℝ y t := by
      by_contra hbad
      exact htS.2 (hN_sub hbad)
    have hdx : DifferentiableAt ℝ x_lim t :=
      (ContinuousLinearMap.fst ℝ E ℝ).differentiableAt.comp t hgood.2
    have hfu := (hu_spec t).1
    simp only [v₁, htS, ↓reduceIte, f_cur] at hfu
    rw [hfu]
    exact hdx.hasDerivAt
  refine ⟨x_lim, u_opt, hadm_opt, fun x u hadm ↦ ?_⟩
  have hx_cont_opt : ContinuousOn x_lim (Icc a b) := hx_Lip.continuous.continuousOn
  have hL_opt_int : IntegrableOn (fun t ↦ L t (x_lim t) (u_opt t)) (Icc a b) :=
    integrableOn_comp_cont_meas hab.le hL_cont hx_cont_opt hu_meas
      (hL_bound_adm x_lim u_opt hadm_opt)
  have hz_ac : AbsolutelyContinuousOnInterval z_lim a b :=
    hz_Lip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hz_deriv_int : IntegrableOn (deriv z_lim) (Icc a b) := by
    refine (integrableOn_const (C := M_B) (hs := measure_Icc_lt_top.ne)).mono'
      (measurable_deriv z_lim).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    by_cases hdz : DifferentiableAt ℝ z_lim t
    · have h_tend := hdz.hasDerivAt.tendsto_slope_zero_right.norm
      refine le_of_tendsto h_tend ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with h hh
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh.1, Real.norm_eq_abs,
        ← Real.dist_eq, inv_mul_le_iff₀ hh.1]
      exact (hz_Lip.dist_le_mul (t + h) t).trans_eq
        (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh.1, mul_comm]; rfl)
    · simp [deriv_zero_of_not_differentiableAt hdz, hMB_nn]
  have hz_eq_sub : ∫ t in a..b, deriv z_lim t = z_lim b := by
    rw [hz_ac.integral_deriv_eq_sub, hz_init, sub_zero]
  have hL_le_z : (∫ t in a..b, L t (x_lim t) (u_opt t)) ≤ z_lim b := by
    rw [← hz_eq_sub]
    refine intervalIntegral.integral_mono_ae_restrict hab.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hL_opt_int)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hz_deriv_int) ?_
    filter_upwards [hS_ae] with t htS
    have hLu := (hu_spec t).2
    simpa only [v₂, htS, ↓reduceIte, L_cur] using hLu
  have hlim_cost : Tendsto (fun n ↦ bolzaCost L Φ a b (x_seq (φ n)) (u_seq (φ n)))
      atTop (𝓝 (Φ (x_lim b) + z_lim b)) := by
    have hx_lim : Tendsto (fun n ↦ x_seq (φ n) b) atTop (𝓝 (x_lim b)) :=
      continuous_fst.continuousAt.tendsto.comp (hunif_orig.tendsto_at (right_mem_Icc.mpr hab.le))
    have hz_lim : Tendsto (fun n ↦ z_seq (φ n) b) atTop (𝓝 (z_lim b)) :=
      continuous_snd.continuousAt.tendsto.comp (hunif_orig.tendsto_at (right_mem_Icc.mpr hab.le))
    exact (hΦ_cont.continuousAt.tendsto.comp hx_lim).add hz_lim
  have h_upper : Tendsto (fun n ↦ J_inf + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 J_inf) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
    simpa only [one_div, add_zero] using tendsto_const_nhds.add hinv
  have hle_inf : Φ (x_lim b) + z_lim b ≤ J_inf :=
    le_of_tendsto_of_tendsto hlim_cost h_upper
      (Eventually.of_forall fun n ↦ (hcost_seq (φ n)).le)
  have hinf_le : J_inf ≤ bolzaCost L Φ a b x u :=
    csInf_le hcosts_bdd ⟨x, u, hadm, rfl⟩
  dsimp [bolzaCost] at hinf_le ⊢
  linarith

end FilippovCesariExistence

end OptimalControl
end OptimizationDynamics
