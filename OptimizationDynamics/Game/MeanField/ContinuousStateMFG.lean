/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.MeasurableLIntegral
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Selection

/-!
# Continuous-state discounted mean-field games (`20.05`–`20.08`)

Formalizes discounted mean-field games on arbitrary nonempty compact Polish state-action spaces
`(X, A)` where both the running cost `c(x, a, μ)` and the Markov transition kernel
`P(· | x, a, μ) ∈ ProbabilityMeasure X` depend jointly continuously on `(x, a, μ)`:

- **`20.05` (Representative-agent control)**: `bellmanOp G μ : C(X, ℝ) → C(X, ℝ)` as a
  `γ`-contraction, continuous Bellman value `representativeValue G μ`, joint continuity in `μ`
  (`continuous_representativeValue`), measurable stationary optimal policy selection
  (`exists_measurable_optimal_policy`), and full-history measurable strategy verification
  (`bellman_verification_history`), with exact attainment by measurable optimal stationary
  policies (`historyReturn_stationary_optimal_eq`).

Population consistency, equilibrium, and existence (`20.06`–`20.08`) are developed in
`ContinuousStateMFGEquilibrium`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace OptimizationDynamics.ContinuousMFG

section TopologyAndMeasurability

/-- Pushforward of a probability measure along a measurable map. -/
def probMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbabilityMeasure α) (f : α → β) (hf : Measurable f) : ProbabilityMeasure β :=
  ⟨(μ : Measure α).map f, ⟨by
    rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩

/-- Uniform continuity on compact products gives sup-norm continuity of parameterized families of
continuous functions on a compact space. -/
theorem continuous_eval_sup_of_compact {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    [CompactSpace W] {F : Z → W → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun z : Z ↦
      (⟨F z, hF.comp (continuous_const.prodMk continuous_id)⟩ : C(W, ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h4 : 0 < ε / 4 := div_pos hε (by norm_num)
  have hstep : ∀ w : W, ∃ U : Set Z, z₀ ∈ U ∧ IsOpen U ∧
      ∃ V : Set W, w ∈ V ∧ IsOpen V ∧ ∀ z ∈ U, ∀ w' ∈ V, |F z w' - F z₀ w| < ε / 4 := by
    intro w
    have hpre : IsOpen ((Function.uncurry F) ⁻¹' Metric.ball (F z₀ w) (ε / 4)) :=
      Metric.isOpen_ball.preimage hF
    have hmem : (z₀, w) ∈ (Function.uncurry F) ⁻¹' Metric.ball (F z₀ w) (ε / 4) := by
      simp [Metric.mem_ball, h4]
    obtain ⟨U, V, hU, hV, hzU, hwV, hUV⟩ := isOpen_prod_iff.1 hpre z₀ w hmem
    refine ⟨U, hzU, hU, V, hwV, hV, fun z hz w' hw' ↦ ?_⟩
    simpa [Real.dist_eq] using hUV (mk_mem_prod hz hw')
  choose U hUz hUo V hwV hVo hUV using hstep
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVo fun w _ ↦ mem_iUnion.mpr ⟨w, hwV w⟩
  have hU₀_mem : (⋂ w ∈ s, U w) ∈ 𝓝 z₀ :=
    (isOpen_biInter_finset fun w _ ↦ hUo w).mem_nhds (mem_iInter₂.mpr fun w _ ↦ hUz w)
  filter_upwards [hU₀_mem] with z hz
  rw [ContinuousMap.dist_lt_iff hε]
  intro w'
  obtain ⟨w, hws, hw'V⟩ := mem_iUnion₂.1 (hs (mem_univ w'))
  have h1 : |F z w' - F z₀ w| < ε / 4 := hUV w z (mem_iInter₂.1 hz w hws) w' hw'V
  have h2 : |F z₀ w' - F z₀ w| < ε / 4 := hUV w z₀ (hUz w) w' hw'V
  calc
    dist (F z w') (F z₀ w') = |F z w' - F z₀ w'| := Real.dist_eq _ _
    _ ≤ |F z w' - F z₀ w| + |F z₀ w - F z₀ w'| := abs_sub_le _ _ _
    _ = |F z w' - F z₀ w| + |F z₀ w' - F z₀ w| := by rw [abs_sub_comm (F z₀ w) (F z₀ w')]
    _ < ε / 4 + ε / 4 := add_lt_add h1 h2
    _ = ε / 2 := by ring
    _ < ε := half_lt_self hε

/-- Integrals of a continuous function against a probability measure are bounded by its sup norm. -/
theorem abs_integral_le_norm {W : Type*} [TopologicalSpace W] [CompactSpace W]
    [MeasurableSpace W] (η : Measure W) [IsProbabilityMeasure η]
    (v : C(W, ℝ)) : |∫ w, v w ∂η| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := η) (f := fun w ↦ v w)
    (ae_of_all _ fun w ↦ v.norm_coe_le_norm w)

/-- Integrals of two continuous functions against a probability measure differ by at most their
sup distance. -/
theorem abs_integral_sub_le_dist {W : Type*} [TopologicalSpace W] [CompactSpace W]
    [MeasurableSpace W] [OpensMeasurableSpace W] (η : Measure W) [IsProbabilityMeasure η]
    (v₁ v₂ : C(W, ℝ)) : |∫ w, v₁ w ∂η - ∫ w, v₂ w ∂η| ≤ dist v₁ v₂ := by
  have hi : ∀ v : C(W, ℝ), Integrable (fun w ↦ v w) η := fun v ↦
    Integrable.of_bound v.continuous.aestronglyMeasurable ‖v‖
      (ae_of_all _ fun w ↦ v.norm_coe_le_norm w)
  rw [← integral_sub (hi v₁) (hi v₂), ← Real.norm_eq_abs]
  have hpt : ∀ w, ‖v₁ w - v₂ w‖ ≤ dist v₁ v₂ := fun w ↦ by
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist w
  simpa using norm_integral_le_of_norm_le_const (μ := η) (f := fun w ↦ v₁ w - v₂ w)
    (ae_of_all _ hpt)

/-- Integration of continuous functions against Borel probability measures is jointly continuous
in `(f, η) ∈ C(W, ℝ) × ProbabilityMeasure W` on a compact space `W`. -/
theorem continuous_integral_continuousMap_prod {W : Type*} [TopologicalSpace W] [CompactSpace W]
    [MeasurableSpace W] [OpensMeasurableSpace W] :
    Continuous fun p : C(W, ℝ) × ProbabilityMeasure W ↦ ∫ w, p.1 w ∂(p.2 : Measure W) := by
  refine continuous_prod_of_continuous_lipschitzWith _ 1 (fun v ↦ ?_) (fun η ↦ ?_)
  · exact ProbabilityMeasure.continuous_integral_continuousMap v
  · refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_integral_sub_le_dist (η : Measure W) v₁ v₂

/-- Joint continuity of `(z, η) ↦ ∫ w, F z w ∂(η : Measure W)` on compact `W`. -/
theorem continuous_integral_param {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    [CompactSpace W] [MeasurableSpace W] [OpensMeasurableSpace W] {F : Z → W → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous fun p : Z × ProbabilityMeasure W ↦ ∫ w, F p.1 w ∂(p.2 : Measure W) :=
  continuous_integral_continuousMap_prod.comp
    ((continuous_eval_sup_of_compact hF).comp continuous_fst |>.prodMk continuous_snd)

/-- Parametric infimum over a nonempty compact space preserves continuity. -/
theorem continuous_compact_inf {Z A : Type*} [TopologicalSpace Z] [TopologicalSpace A]
    [CompactSpace A] [Nonempty A] {F : Z → A → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun z : Z ↦ ⨅ a : A, F z a := by
  have hb : ∀ z : Z, BddBelow (range (F z)) := fun z ↦ by
    have hc : Continuous fun a : A ↦ F z a :=
      hF.comp ((continuous_const (y := z)).prodMk continuous_id)
    simpa only [← image_univ] using (isCompact_univ.image hc).bddBelow
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a₀, _, ha₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (hF.comp ((continuous_const (y := z₀)).prodMk continuous_id)).continuousOn
  have ha₀_eq : (⨅ a : A, F z₀ a) = F z₀ a₀ :=
    le_antisymm (ciInf_le (hb z₀) a₀) (le_ciInf fun a ↦ ha₀ (mem_univ a))
  have hupper : ∀ᶠ z in 𝓝 z₀, (⨅ a : A, F z a) < (⨅ a : A, F z₀ a) + ε := by
    have hcont_a₀ : Continuous fun z : Z ↦ F z a₀ :=
      hF.comp (continuous_id.prodMk (continuous_const (y := a₀)))
    filter_upwards [Metric.tendsto_nhds.1 hcont_a₀.continuousAt ε hε] with z hz
    have hle : (⨅ a : A, F z a) ≤ F z a₀ := ciInf_le (hb z) a₀
    rw [Real.dist_eq] at hz
    linarith [(abs_lt.1 hz).2]
  have hlower : ∀ᶠ z in 𝓝 z₀, (⨅ a : A, F z₀ a) - ε < ⨅ a : A, F z a := by
    have hstep : ∀ a : A, ∃ U : Set Z, z₀ ∈ U ∧ IsOpen U ∧
        ∃ V : Set A, a ∈ V ∧ IsOpen V ∧ ∀ z ∈ U, ∀ a' ∈ V, (⨅ b, F z₀ b) - ε / 2 < F z a' := by
      intro a
      have hpre : IsOpen ((Function.uncurry F) ⁻¹' Metric.ball (F z₀ a) (ε / 2)) :=
        Metric.isOpen_ball.preimage hF
      have hmem : (z₀, a) ∈ (Function.uncurry F) ⁻¹' Metric.ball (F z₀ a) (ε / 2) := by
        simp [Metric.mem_ball, half_pos hε]
      obtain ⟨U, V, hU, hV, hzU, haV, hUV⟩ := isOpen_prod_iff.1 hpre z₀ a hmem
      refine ⟨U, hzU, hU, V, haV, hV, fun z hz a' ha' ↦ ?_⟩
      have hdist : |F z a' - F z₀ a| < ε / 2 := by
        simpa [Real.dist_eq] using hUV (mk_mem_prod hz ha')
      have hinf : (⨅ b, F z₀ b) ≤ F z₀ a := ciInf_le (hb z₀) a
      linarith [(abs_lt.1 hdist).1]
    choose U hUz hUo V haV hVo hUV using hstep
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVo fun a _ ↦ mem_iUnion.mpr ⟨a, haV a⟩
    have hU₀_mem : (⋂ a ∈ s, U a) ∈ 𝓝 z₀ :=
      (isOpen_biInter_finset fun a _ ↦ hUo a).mem_nhds (mem_iInter₂.mpr fun a _ ↦ hUz a)
    filter_upwards [hU₀_mem] with z hz
    have hle : (⨅ b, F z₀ b) - ε / 2 ≤ ⨅ a, F z a := by
      refine le_ciInf fun a' ↦ ?_
      obtain ⟨a, has, ha'V⟩ := mem_iUnion₂.1 (hs (mem_univ a'))
      exact (hUV a z (mem_iInter₂.1 hz a has) a' ha'V).le
    linarith [half_lt_self hε]
  filter_upwards [hupper, hlower] with z hup hlo
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Portmanteau measurability: any continuous map into `ProbabilityMeasure W` on a Borel
pseudometrizable space is measurable as a Giry map into `Measure W`. -/
theorem measurable_toMeasure_of_continuous {Z W : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [TopologicalSpace W] [TopologicalSpace.PseudoMetrizableSpace W]
    [MeasurableSpace W] [BorelSpace W] {g : Z → ProbabilityMeasure W} (hg : Continuous g) :
    Measurable fun z : Z ↦ (g z : Measure W) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {s : Set W | IsOpen s}) (BorelSpace.measurable_eq.trans rfl) isPiSystem_isOpen ?_
  intro U hU
  refine LowerSemicontinuous.measurable ?_
  rw [lowerSemicontinuous_iff_le_liminf]
  intro z
  exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hg.tendsto z) hU

theorem isProbabilityMeasure_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : Measure α) [IsProbabilityMeasure m] (κ : α → Measure β) (hκm : Measurable κ)
    (hκp : ∀ a, IsProbabilityMeasure (κ a)) : IsProbabilityMeasure (m.bind κ) := by
  refine ⟨?_⟩
  rw [Measure.bind_apply MeasurableSet.univ hκm.aemeasurable]
  simp [measure_univ]

theorem integral_bind_of_bounded {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : Measure α) [IsProbabilityMeasure m] (κ : α → Measure β) (hκm : Measurable κ)
    (hκp : ∀ a, IsProbabilityMeasure (κ a)) {f : β → ℝ} (hf : Measurable f)
    {C : ℝ} (hf_bdd : ∀ b, |f b| ≤ C) :
    ∫ b, f b ∂(m.bind κ) = ∫ a, (∫ b, f b ∂(κ a)) ∂m := by
  have : IsProbabilityMeasure (m.bind κ) := isProbabilityMeasure_bind m κ hκm hκp
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have h_nn : ∀ {g : β → ℝ}, Measurable g → (∀ b, |g b| ≤ max C 0) → (∀ b, 0 ≤ g b) →
      ∫ b, g b ∂(m.bind κ) = ∫ a, (∫ b, g b ∂(κ a)) ∂m := by
    intro g hg hg_bdd hg_nn
    have hm_meas : Measurable fun a ↦ ∫⁻ b, ENNReal.ofReal (g b) ∂(κ a) :=
      (Measure.measurable_lintegral hg.ennreal_ofReal).comp hκm
    have hl_lt : ∀ a, ∫⁻ b, ENNReal.ofReal (g b) ∂(κ a) < ⊤ := fun a ↦ by
      calc
        ∫⁻ b, ENNReal.ofReal (g b) ∂(κ a)
            ≤ ∫⁻ _, ENNReal.ofReal (max C 0) ∂(κ a) := lintegral_mono fun b ↦
              ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hg_bdd b))
        _ = ENNReal.ofReal (max C 0) := by simp
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hm_toReal : ∫ a, (∫⁻ b, ENNReal.ofReal (g b) ∂(κ a)).toReal ∂m =
        (∫⁻ a, ∫⁻ b, ENNReal.ofReal (g b) ∂(κ a) ∂m).toReal :=
      integral_toReal hm_meas.aemeasurable (ae_of_all _ hl_lt)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg.aestronglyMeasurable,
      Measure.lintegral_bind hκm.aemeasurable hg.ennreal_ofReal.aemeasurable, ← hm_toReal]
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg.aestronglyMeasurable).symm
  let fp : β → ℝ := fun b ↦ max (f b) 0
  let fm : β → ℝ := fun b ↦ max (-f b) 0
  have hfp_m : Measurable fp := hf.max measurable_const
  have hfm_m : Measurable fm := hf.neg.max measurable_const
  have hfp_bdd : ∀ b, |fp b| ≤ max C 0 := fun b ↦ by
    have h0 : 0 ≤ fp b := le_max_right _ _
    rw [abs_of_nonneg h0]
    exact max_le ((le_abs_self _).trans ((hf_bdd b).trans (le_max_left _ _))) hC0
  have hfm_bdd : ∀ b, |fm b| ≤ max C 0 := fun b ↦ by
    have h0 : 0 ≤ fm b := le_max_right _ _
    rw [abs_of_nonneg h0]
    exact max_le ((le_abs_self _).trans (by rw [abs_neg]; exact (hf_bdd b).trans (le_max_left _ _)))
      hC0
  have hf_eq : f = fun b ↦ fp b - fm b := by
    ext b
    simp only [fp, fm]
    rcases le_total 0 (f b) with h | h <;> simp [h]
  have hfp_eq := h_nn hfp_m hfp_bdd (fun b ↦ le_max_right _ _)
  have hfm_eq := h_nn hfm_m hfm_bdd (fun b ↦ le_max_right _ _)
  have hfp_i : Integrable fp (m.bind κ) :=
    Integrable.of_bound hfp_m.aestronglyMeasurable (max C 0) (ae_of_all _ hfp_bdd)
  have hfm_i : Integrable fm (m.bind κ) :=
    Integrable.of_bound hfm_m.aestronglyMeasurable (max C 0) (ae_of_all _ hfm_bdd)
  have hfp_a : Integrable (fun a ↦ ∫ b, fp b ∂(κ a)) m := by
    have hm_toReal : Measurable fun a ↦ (∫⁻ b, ENNReal.ofReal (fp b) ∂(κ a)).toReal :=
      ((Measure.measurable_lintegral hfp_m.ennreal_ofReal).comp hκm).ennreal_toReal
    have hm_int : Measurable fun a ↦ ∫ b, fp b ∂(κ a) := by
      have heq : (fun a ↦ ∫ b, fp b ∂(κ a)) =
          fun a ↦ (∫⁻ b, ENNReal.ofReal (fp b) ∂(κ a)).toReal := by
        ext a
        exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun b ↦ le_max_right _ _)
          hfp_m.aestronglyMeasurable
      rw [heq]
      exact hm_toReal
    refine Integrable.of_bound hm_int.aestronglyMeasurable (max C 0) (ae_of_all _ fun a ↦ ?_)
    calc
      ‖∫ b, fp b ∂(κ a)‖ ≤ ∫ b, ‖fp b‖ ∂(κ a) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, max C 0 ∂(κ a) := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const _) (ae_of_all _ fun b ↦ by simpa [Real.norm_eq_abs] using hfp_bdd b)
      _ = max C 0 := by simp
  have hfm_a : Integrable (fun a ↦ ∫ b, fm b ∂(κ a)) m := by
    have hm_toReal : Measurable fun a ↦ (∫⁻ b, ENNReal.ofReal (fm b) ∂(κ a)).toReal :=
      ((Measure.measurable_lintegral hfm_m.ennreal_ofReal).comp hκm).ennreal_toReal
    have hm_int : Measurable fun a ↦ ∫ b, fm b ∂(κ a) := by
      have heq : (fun a ↦ ∫ b, fm b ∂(κ a)) =
          fun a ↦ (∫⁻ b, ENNReal.ofReal (fm b) ∂(κ a)).toReal := by
        ext a
        exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun b ↦ le_max_right _ _)
          hfm_m.aestronglyMeasurable
      rw [heq]
      exact hm_toReal
    refine Integrable.of_bound hm_int.aestronglyMeasurable (max C 0) (ae_of_all _ fun a ↦ ?_)
    calc
      ‖∫ b, fm b ∂(κ a)‖ ≤ ∫ b, ‖fm b‖ ∂(κ a) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, max C 0 ∂(κ a) := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const _) (ae_of_all _ fun b ↦ by simpa [Real.norm_eq_abs] using hfm_bdd b)
      _ = max C 0 := by simp
  rw [hf_eq, integral_sub hfp_i hfm_i, hfp_eq, hfm_eq, ← integral_sub hfp_a hfm_a]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  have h1 : Integrable fp (κ a) :=
    Integrable.of_bound hfp_m.aestronglyMeasurable (max C 0) (ae_of_all _ hfp_bdd)
  have h2 : Integrable fm (κ a) :=
    Integrable.of_bound hfm_m.aestronglyMeasurable (max C 0) (ae_of_all _ hfm_bdd)
  exact (integral_sub h1 h2).symm

end TopologyAndMeasurability

section DefinitionAndBellman

/-- A continuous-state discounted mean-field game `(X, A)` on compact Polish state-action spaces
with jointly continuous cost `c(x, a, μ)` and population-dependent transition kernel
`P(· | x, a, μ) ∈ ProbabilityMeasure X`. -/
structure ContinuousStateMFG (X A : Type*) [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace A] [CompactSpace A]
    [PolishSpace A] [Nonempty A] [MeasurableSpace A] [BorelSpace A] where
  /-- Initial state distribution `μ₀`. -/
  init : ProbabilityMeasure X
  /-- Discount factor `γ ∈ [0, 1)`. -/
  discount : ℝ
  discount_nonneg : 0 ≤ discount
  discount_lt_one : discount < 1
  /-- Running cost `c(x, a, μ)`. -/
  cost : X → A → ProbabilityMeasure X → ℝ
  cost_continuous : Continuous fun p : (X × A) × ProbabilityMeasure X ↦ cost p.1.1 p.1.2 p.2
  /-- Population-dependent Markov transition kernel `P(· | x, a, μ)`. -/
  transition : X → A → ProbabilityMeasure X → ProbabilityMeasure X
  transition_continuous :
    Continuous fun p : (X × A) × ProbabilityMeasure X ↦ transition p.1.1 p.1.2 p.2

variable {X A : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace A] [CompactSpace A] [PolishSpace A]
  [Nonempty A] [MeasurableSpace A] [BorelSpace A]

theorem cost_bounded (G : ContinuousStateMFG X A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x a μ, |G.cost x a μ| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn G.cost_continuous.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x a μ ↦ ?_⟩
  have hle := hC ((x, a), μ) (mem_univ _)
  rw [Real.norm_eq_abs] at hle
  exact hle.trans (le_max_left C 0)

theorem cost_integrable (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure (X × A)) :
    Integrable (fun p : X × A ↦ G.cost p.1 p.2 μ) (ν : Measure (X × A)) := by
  obtain ⟨C, _, hC⟩ := cost_bounded G
  have hcont : Continuous fun p : X × A ↦ G.cost p.1 p.2 μ :=
    G.cost_continuous.comp (continuous_id.prodMk continuous_const)
  exact Integrable.of_bound hcont.aestronglyMeasurable C (ae_of_all _ fun p ↦ hC p.1 p.2 μ)

theorem continuous_cost_integral (G : ContinuousStateMFG X A) :
    Continuous fun p : ProbabilityMeasure X × ProbabilityMeasure (X × A) ↦
      ∫ q, G.cost q.1 q.2 p.1 ∂(p.2 : Measure (X × A)) := by
  let F : ProbabilityMeasure X → (X × A) → ℝ := fun μ q ↦ G.cost q.1 q.2 μ
  have hF : Continuous (Function.uncurry F) :=
    G.cost_continuous.comp (continuous_snd.prodMk continuous_fst)
  exact continuous_integral_param hF

/-- State-action Bellman Q-value `c(x, a, μ) + γ ∫ v(y) P(dy | x, a, μ)`. -/
def bellmanQ (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X) (v : C(X, ℝ))
    (x : X) (a : A) : ℝ :=
  G.cost x a μ + G.discount * ∫ y, v y ∂(G.transition x a μ : Measure X)

theorem bellmanQ_continuous (G : ContinuousStateMFG X A) :
    Continuous fun p : ((X × ProbabilityMeasure X) × C(X, ℝ)) × A ↦
      bellmanQ G p.1.1.2 p.1.2 p.1.1.1 p.2 := by
  have hcost : Continuous fun p : ((X × ProbabilityMeasure X) × C(X, ℝ)) × A ↦
      G.cost p.1.1.1 p.2 p.1.1.2 :=
    G.cost_continuous.comp
      (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd).prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_fst)))
  have htrans : Continuous fun p : ((X × ProbabilityMeasure X) × C(X, ℝ)) × A ↦
      G.transition p.1.1.1 p.2 p.1.1.2 :=
    G.transition_continuous.comp
      (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd).prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_fst)))
  have hint : Continuous fun p : ((X × ProbabilityMeasure X) × C(X, ℝ)) × A ↦
      ∫ y, p.1.2 y ∂(G.transition p.1.1.1 p.2 p.1.1.2 : Measure X) := by
    let F : C(X, ℝ) → X → ℝ := fun v y ↦ v y
    have hF : Continuous (Function.uncurry F) := continuous_eval
    have hc := continuous_integral_param (Z := C(X, ℝ)) (W := X) hF
    exact hc.comp ((continuous_snd.comp continuous_fst).prodMk htrans)
  exact hcost.add (continuous_const.mul hint)

/-- Representative-agent discounted Bellman operator on `C(X, ℝ)` for a frozen mean field `μ`. -/
def bellmanOp (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X) (v : C(X, ℝ)) : C(X, ℝ) where
  toFun x := ⨅ a : A, bellmanQ G μ v x a
  continuous_toFun := by
    have hq : Continuous fun p : X × A ↦ bellmanQ G μ v p.1 p.2 :=
      (bellmanQ_continuous G).comp
        (((continuous_fst.prodMk continuous_const).prodMk continuous_const).prodMk continuous_snd)
    exact continuous_compact_inf hq

theorem bellmanOp_le_bellmanQ (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (v : C(X, ℝ)) (x : X) (a : A) :
    bellmanOp G μ v x ≤ bellmanQ G μ v x a := by
  have hq : Continuous fun b : A ↦ bellmanQ G μ v x b :=
    (bellmanQ_continuous G).comp ((continuous_const (y := ((x, μ), v))).prodMk continuous_id)
  have hb : BddBelow (range fun b : A ↦ bellmanQ G μ v x b) := by
    simpa only [← image_univ] using (isCompact_univ.image hq).bddBelow
  exact ciInf_le hb a

theorem bellmanOp_dist_le (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (v₁ v₂ : C(X, ℝ)) :
    dist (bellmanOp G μ v₁) (bellmanOp G μ v₂) ≤ G.discount * dist v₁ v₂ := by
  rw [ContinuousMap.dist_le (mul_nonneg G.discount_nonneg dist_nonneg)]
  intro x
  have hdiff : ∀ a : A, |bellmanQ G μ v₁ x a - bellmanQ G μ v₂ x a| ≤
      G.discount * dist v₁ v₂ := by
    intro a
    have h := abs_integral_sub_le_dist (G.transition x a μ : Measure X) v₁ v₂
    have heq : bellmanQ G μ v₁ x a - bellmanQ G μ v₂ x a =
        G.discount * (∫ y, v₁ y ∂(G.transition x a μ : Measure X) -
          ∫ y, v₂ y ∂(G.transition x a μ : Measure X)) := by
      simp only [bellmanQ]
      ring
    rw [heq, abs_mul, abs_of_nonneg G.discount_nonneg]
    exact mul_le_mul_of_nonneg_left h G.discount_nonneg
  have hmin : ∀ v : C(X, ℝ), ∃ a : A, bellmanOp G μ v x = bellmanQ G μ v x a := by
    intro v
    have hq : Continuous fun a : A ↦ bellmanQ G μ v x a :=
      (bellmanQ_continuous G).comp ((continuous_const (y := ((x, μ), v))).prodMk continuous_id)
    obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty hq.continuousOn
    have hb : BddBelow (range fun a : A ↦ bellmanQ G μ v x a) := by
      simpa only [← image_univ] using (isCompact_univ.image hq).bddBelow
    exact ⟨a, le_antisymm (ciInf_le hb a) (le_ciInf fun b ↦ ha (mem_univ b))⟩
  obtain ⟨a₁, ha₁⟩ := hmin v₁
  obtain ⟨a₂, ha₂⟩ := hmin v₂
  have h12 : bellmanOp G μ v₁ x - bellmanOp G μ v₂ x ≤ G.discount * dist v₁ v₂ := by
    have := bellmanOp_le_bellmanQ G μ v₁ x a₂
    linarith [(abs_le.1 (hdiff a₂)).2]
  have h21 : bellmanOp G μ v₂ x - bellmanOp G μ v₁ x ≤ G.discount * dist v₁ v₂ := by
    have := bellmanOp_le_bellmanQ G μ v₂ x a₁
    linarith [(abs_le.1 (hdiff a₁)).1]
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, h12⟩

theorem bellmanOp_contracting (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X) :
    ContractingWith (Real.toNNReal G.discount) (bellmanOp G μ) := by
  have hcoe : (Real.toNNReal G.discount : ℝ) = G.discount := Real.coe_toNNReal _ G.discount_nonneg
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  · rw [← NNReal.coe_lt_coe, hcoe, NNReal.coe_one]
    exact G.discount_lt_one
  · rw [hcoe]
    exact bellmanOp_dist_le G μ v₁ v₂

/-- Representative-agent optimal discounted value function `V_μ ∈ C(X, ℝ)` (`20.05`). -/
def representativeValue (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X) : C(X, ℝ) :=
  (bellmanOp_contracting G μ).fixedPoint (bellmanOp G μ)

theorem representativeValue_bellman_eq (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X) :
    bellmanOp G μ (representativeValue G μ) = representativeValue G μ :=
  (bellmanOp_contracting G μ).fixedPoint_isFixedPt

theorem representativeValue_le_bellmanQ (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (x : X) (a : A) :
    representativeValue G μ x ≤ bellmanQ G μ (representativeValue G μ) x a := by
  have hle := bellmanOp_le_bellmanQ G μ (representativeValue G μ) x a
  rwa [representativeValue_bellman_eq G μ] at hle

/-- **Joint continuity of the representative-agent Bellman value (`20.05`, `[huang2006]`).**
The map `μ ↦ representativeValue G μ` is continuous from `ProbabilityMeasure X` (weak topology)
into `C(X, ℝ)` (supremum norm).
This differs from `[huang2006]` by establishing uniform sup-norm continuity abstractly via the
`γ`-contraction estimate and compact-product equicontinuity of `bellmanOp`. -/
@[main_result, cite huang2006 "Section 3 (Continuous-state Bellman value regularity)"
    (relation := adapted)]
theorem continuous_representativeValue (G : ContinuousStateMFG X A) :
    Continuous (representativeValue G) := by
  have h1g : 0 < 1 - G.discount := sub_pos.mpr G.discount_lt_one
  rw [continuous_iff_continuousAt]
  intro μ₀
  have hcont_op : Continuous fun p : ProbabilityMeasure X × X ↦
      bellmanOp G p.1 (representativeValue G μ₀) p.2 := by
    let F : (ProbabilityMeasure X × X) → A → ℝ := fun p a ↦
      bellmanQ G p.1 (representativeValue G μ₀) p.2 a
    have hF : Continuous (Function.uncurry F) :=
      (bellmanQ_continuous G).comp
        ((((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst)).prodMk
          continuous_const).prodMk continuous_snd)
    exact continuous_compact_inf hF
  have hsup : Continuous fun μ : ProbabilityMeasure X ↦
      bellmanOp G μ (representativeValue G μ₀) :=
    ContinuousMap.continuous_of_continuous_uncurry _ hcont_op
  have hkey : ∀ μ : ProbabilityMeasure X,
      dist (representativeValue G μ) (representativeValue G μ₀) ≤
        (1 - G.discount)⁻¹ * dist (bellmanOp G μ (representativeValue G μ₀))
          (bellmanOp G μ₀ (representativeValue G μ₀)) := by
    intro μ
    have h1 : dist (representativeValue G μ) (representativeValue G μ₀) ≤
        G.discount * dist (representativeValue G μ) (representativeValue G μ₀) +
          dist (bellmanOp G μ (representativeValue G μ₀))
            (bellmanOp G μ₀ (representativeValue G μ₀)) := by
      have htri := dist_triangle (bellmanOp G μ (representativeValue G μ))
        (bellmanOp G μ (representativeValue G μ₀)) (bellmanOp G μ₀ (representativeValue G μ₀))
      rw [representativeValue_bellman_eq G μ, representativeValue_bellman_eq G μ₀] at htri
      have hc := bellmanOp_dist_le G μ (representativeValue G μ) (representativeValue G μ₀)
      rw [representativeValue_bellman_eq G μ] at hc
      rw [representativeValue_bellman_eq G μ₀]
      linarith
    rw [le_inv_mul_iff₀ h1g]
    linarith
  have htend : Tendsto (fun μ : ProbabilityMeasure X ↦ (1 - G.discount)⁻¹ *
      dist (bellmanOp G μ (representativeValue G μ₀))
        (bellmanOp G μ₀ (representativeValue G μ₀))) (𝓝 μ₀) (𝓝 0) := by
    have hc : Tendsto (fun _ : ProbabilityMeasure X ↦ bellmanOp G μ₀ (representativeValue G μ₀))
        (𝓝 μ₀) (𝓝 (bellmanOp G μ₀ (representativeValue G μ₀))) := tendsto_const_nhds
    have h1 : Tendsto (fun μ : ProbabilityMeasure X ↦
        dist (bellmanOp G μ (representativeValue G μ₀))
          (bellmanOp G μ₀ (representativeValue G μ₀))) (𝓝 μ₀) (𝓝 0) := by
      simpa using (hsup.tendsto μ₀).dist hc
    simpa using h1.const_mul (1 - G.discount)⁻¹
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) hkey htend)

/-- **Measurable optimal stationary policy selection (`20.05`).**
For any frozen mean-field distribution `μ : ProbabilityMeasure X`, there exists a Borel-measurable
stationary policy `π : X → A` attaining the Bellman optimum everywhere on `X`.
This differs from `[carmona2018]` by constructing the measurable selector directly from joint
continuity of the Bellman Q-function on compact Polish spaces. -/
@[main_result, cite carmona2018 "Chapter 1–2 (Measurable Bellman optimal selector)"
    (relation := adapted)]
theorem exists_measurable_optimal_policy (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X) :
    ∃ π : X → A, Measurable π ∧
      ∀ x : X, bellmanQ G μ (representativeValue G μ) x (π x) = representativeValue G μ x := by
  let F : X → A → ℝ := fun x a ↦ bellmanQ G μ (representativeValue G μ) x a
  have hF : Continuous (Function.uncurry F) :=
    (bellmanQ_continuous G).comp
      (((continuous_fst.prodMk continuous_const).prodMk continuous_const).prodMk continuous_snd)
  have hmin : ∀ x : X, ∃ a : A, IsMinOn (F x) univ a := fun x ↦ by
    obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (hF.comp ((continuous_const (y := x)).prodMk continuous_id)).continuousOn
    exact ⟨a, ha⟩
  obtain ⟨π, hπm, hπmin⟩ :=
    OptimizationDynamics.Correspondence.exists_measurable_isMinOn_of_continuous hF hmin
  refine ⟨π, hπm, fun x ↦ ?_⟩
  conv_rhs => rw [← representativeValue_bellman_eq G μ]
  change F x (π x) = ⨅ a : A, F x a
  have hq : Continuous fun a : A ↦ F x a :=
    hF.comp ((continuous_const (y := x)).prodMk continuous_id)
  have hb : BddBelow (range fun a : A ↦ F x a) := by
    simpa only [← image_univ] using (isCompact_univ.image hq).bddBelow
  exact le_antisymm (le_ciInf fun a ↦ hπmin x (mem_univ a)) (ciInf_le hb (π x))

end DefinitionAndBellman

section FullHistoryPolicies

variable {X A : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace A] [CompactSpace A] [PolishSpace A]
  [Nonempty A] [MeasurableSpace A] [BorelSpace A]

/-- A measurable non-stationary full-history policy assigning actions `step t h x` measurably in
both the prefix trajectory `h : Fin t → X × A` and the current state `x : X`. -/
structure HistoryPolicy (X A : Type*) [MeasurableSpace X] [MeasurableSpace A] where
  /-- Action chosen at time `t` from the past trajectory and the current state. -/
  step : (t : ℕ) → (Fin t → X × A) → X → A
  measurable_step : ∀ t, Measurable (fun p : (Fin t → X × A) × X ↦ step t p.1 p.2)

/-- Lift any Borel-measurable stationary policy `π : X → A` to a full-history policy. -/
def stationaryHistoryPolicy (π : X → A) (hπ : Measurable π) : HistoryPolicy X A where
  step _ _ x := π x
  measurable_step _ := hπ.comp continuous_snd.measurable

theorem measurable_snoc_step (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (σ : HistoryPolicy X A) (t : ℕ) :
    Measurable fun h : Fin (t + 1) → X × A ↦
      ((G.transition (h (Fin.last t)).1 (h (Fin.last t)).2 μ : Measure X).map
        fun y ↦ Fin.snoc (α := fun _ ↦ X × A) h (y, σ.step (t + 1) h y) :
          Measure (Fin (t + 2) → X × A)) := by
  have htrans_m : Measurable fun h : Fin (t + 1) → X × A ↦
      (G.transition (h (Fin.last t)).1 (h (Fin.last t)).2 μ : Measure X) := by
    have hcont : Continuous fun p : X × A ↦ G.transition p.1 p.2 μ :=
      G.transition_continuous.comp (continuous_id.prodMk continuous_const)
    exact (measurable_toMeasure_of_continuous hcont).comp (measurable_pi_apply (Fin.last t))
  have hmap_m : Measurable fun q : (Fin (t + 1) → X × A) × X ↦
      Fin.snoc (α := fun _ ↦ X × A) q.1 (q.2, σ.step (t + 1) q.1 q.2) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
      exact measurable_snd.prodMk (σ.measurable_step (t + 1))
    · simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp measurable_fst
  let k : ProbabilityTheory.Kernel (Fin (t + 1) → X × A) X :=
    ⟨fun h ↦ (G.transition (h (Fin.last t)).1 (h (Fin.last t)).2 μ : Measure X), htrans_m⟩
  have : ProbabilityTheory.IsMarkovKernel k :=
    ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (G.transition _ _ μ : Measure X))⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun h : Fin (t + 1) → X × A ↦
        ((G.transition (h (Fin.last t)).1 (h (Fin.last t)).2 μ : Measure X).map
          fun y ↦ Fin.snoc (α := fun _ ↦ X × A) h (y, σ.step (t + 1) h y)) s) =
      fun h ↦ ∫⁻ y, s.indicator (fun _ ↦ 1)
        (Fin.snoc (α := fun _ ↦ X × A) h (y, σ.step (t + 1) h y)) ∂(k h) := by
    ext h
    have hmap_y : Measurable fun y : X ↦
        Fin.snoc (α := fun _ ↦ X × A) h (y, σ.step (t + 1) h y) :=
      hmap_m.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hmap_y hs, ← setLIntegral_one]
    have hcomp : ∫⁻ y in (fun y : X ↦
          Fin.snoc (α := fun _ ↦ X × A) h (y, σ.step (t + 1) h y)) ⁻¹' s,
        (1 : ℝ≥0∞) ∂(G.transition (h (Fin.last t)).1 (h (Fin.last t)).2 μ : Measure X) =
        ∫⁻ y, ((fun y : X ↦
          Fin.snoc (α := fun _ ↦ X × A) h (y, σ.step (t + 1) h y)) ⁻¹' s).indicator
          (fun _ ↦ 1) y ∂(k h) :=
      (lintegral_indicator (hmap_y hs) fun _ ↦ (1 : ℝ≥0∞)).symm
    rw [hcomp]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : Fin.snoc (α := fun _ ↦ X × A) h (y, σ.step (t + 1) h y) ∈ s <;> simp [hy]
  rw [heq]
  have hind : Measurable fun q : (Fin (t + 1) → X × A) × X ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (Fin.snoc (α := fun _ ↦ X × A) q.1 (q.2, σ.step (t + 1) q.1 q.2)) :=
    measurable_const.indicator (hmap_m hs)
  exact hind.lintegral_kernel_prod_right' (κ := k)

/-- Joint state-action prefix distribution `(x_0, a_0, ..., x_t, a_t)` under full-history policy
`σ` and frozen mean field `μ`. -/
def historyPathLaw (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (σ : HistoryPolicy X A) : (t : ℕ) → ProbabilityMeasure (Fin (t + 1) → X × A)
  | 0 =>
    let f : X → (Fin 1 → X × A) := fun x _ ↦ (x, σ.step 0 Fin.elim0 x)
    have hf : Measurable f :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id.prodMk
        ((σ.measurable_step 0).comp (measurable_const.prodMk measurable_id))
    probMap G.init f hf
  | t + 1 =>
    let η := historyPathLaw G μ σ t
    let κ : (Fin (t + 1) → X × A) → Measure (Fin (t + 2) → X × A) := fun h ↦
      (G.transition (h (Fin.last t)).1 (h (Fin.last t)).2 μ : Measure X).map
        fun y ↦ Fin.snoc (α := fun _ ↦ X × A) h (y, σ.step (t + 1) h y)
    have hκm : Measurable κ := measurable_snoc_step G μ σ t
    have hκp : ∀ h, IsProbabilityMeasure (κ h) := fun h ↦ by
      refine ⟨?_⟩
      have hsn : Measurable fun y : X ↦
          Fin.snoc (α := fun _ ↦ X × A) h (y, σ.step (t + 1) h y) := by
        refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last]
          exact measurable_id.prodMk ((σ.measurable_step (t + 1)).comp
            (measurable_const.prodMk measurable_id))
        · simp only [Fin.snoc_castSucc]
          exact measurable_const
      rw [Measure.map_apply hsn MeasurableSet.univ, preimage_univ, measure_univ]
    ⟨(η : Measure (Fin (t + 1) → X × A)).bind κ, isProbabilityMeasure_bind _ κ hκm hκp⟩

/-- Time-`t` marginal state-action distribution `(x_t, a_t) ∈ ProbabilityMeasure (X × A)`. -/
def historyStepLaw (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (σ : HistoryPolicy X A) (t : ℕ) : ProbabilityMeasure (X × A) :=
  probMap (historyPathLaw G μ σ t) (fun h ↦ h (Fin.last t)) (measurable_pi_apply (Fin.last t))

/-- Normalized discounted expected cost `historyReturn G μ σ` of full-history policy `σ`. -/
def historyReturn (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (σ : HistoryPolicy X A) : ℝ :=
  (1 - G.discount) *
    ∑' t : ℕ, G.discount ^ t * ∫ p, G.cost p.1 p.2 μ ∂(historyStepLaw G μ σ t : Measure (X × A))

theorem historyReturn_summable_of_bounded (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (σ : HistoryPolicy X A) {f : X × A → ℝ} (hf : Continuous f) :
    Summable fun t : ℕ ↦
      G.discount ^ t * ∫ p, f p ∂(historyStepLaw G μ σ t : Measure (X × A)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hbdd : ∀ p : X × A, ‖f p‖ ≤ max C 0 := fun p ↦
    (hC p (mem_univ p)).trans (le_max_left C 0)
  have hg : Summable fun t : ℕ ↦ G.discount ^ t * max C 0 :=
    (summable_geometric_of_lt_one G.discount_nonneg G.discount_lt_one).mul_right (max C 0)
  refine Summable.of_norm_bounded hg fun t ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg G.discount_nonneg t)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg G.discount_nonneg t)
  calc
    ‖∫ p, f p ∂(historyStepLaw G μ σ t : Measure (X × A))‖
        ≤ ∫ p, ‖f p‖ ∂(historyStepLaw G μ σ t : Measure (X × A)) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _, max C 0 ∂(historyStepLaw G μ σ t : Measure (X × A)) :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
        (ae_of_all _ hbdd)
    _ = max C 0 := by simp

theorem historyStepLaw_zero_integral (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (σ : HistoryPolicy X A) (φ : C(X, ℝ)) :
    ∫ p, φ p.1 ∂(historyStepLaw G μ σ 0 : Measure (X × A)) = ∫ x, φ x ∂(G.init : Measure X) := by
  let f0 : X → Fin 1 → X × A := fun x _ ↦ (x, σ.step 0 Fin.elim0 x)
  have hf0 : Measurable f0 := measurable_pi_iff.mpr fun _ ↦
    measurable_id.prodMk ((σ.measurable_step 0).comp (measurable_const.prodMk measurable_id))
  have hlast : Measurable fun h : Fin 1 → X × A ↦ h (Fin.last 0) :=
    measurable_pi_apply (Fin.last 0)
  have hφ_m : AEStronglyMeasurable (fun p : X × A ↦ φ p.1)
      (((G.init : Measure X).map f0).map fun h ↦ h (Fin.last 0)) :=
    (φ.continuous.comp continuous_fst).aestronglyMeasurable
  have heq : (historyStepLaw G μ σ 0 : Measure (X × A)) =
      ((G.init : Measure X).map f0).map fun h ↦ h (Fin.last 0) := rfl
  rw [heq, integral_map (φ := fun h : Fin 1 → X × A ↦ h (Fin.last 0)) hlast.aemeasurable
      (f := fun p : X × A ↦ φ p.1) hφ_m,
    integral_map (φ := f0) hf0.aemeasurable
      (f := fun h : Fin 1 → X × A ↦ φ (h (Fin.last 0)).1)
      ((φ.continuous.measurable.comp measurable_fst).comp hlast).aestronglyMeasurable]

theorem historyStepLaw_succ_integral (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (σ : HistoryPolicy X A) (t : ℕ) (φ : C(X, ℝ)) :
    ∫ p, φ p.1 ∂(historyStepLaw G μ σ (t + 1) : Measure (X × A)) =
      ∫ p, (∫ y, φ y ∂(G.transition p.1 p.2 μ : Measure X))
        ∂(historyStepLaw G μ σ t : Measure (X × A)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn φ.continuous.continuousOn
  have hφ_bdd : ∀ x : X, |φ x| ≤ max C 0 := fun x ↦ by
    have hle := hC x (mem_univ x)
    rw [Real.norm_eq_abs] at hle
    exact hle.trans (le_max_left C 0)
  have hlast : Measurable fun h : Fin (t + 2) → X × A ↦ h (Fin.last (t + 1)) :=
    measurable_pi_apply (Fin.last (t + 1))
  have hφ_m : AEStronglyMeasurable (fun p : X × A ↦ φ p.1)
      (historyStepLaw G μ σ (t + 1) : Measure (X × A)) :=
    (φ.continuous.comp continuous_fst).aestronglyMeasurable
  have heq_step : (historyStepLaw G μ σ (t + 1) : Measure (X × A)) =
      (historyPathLaw G μ σ (t + 1) : Measure (Fin (t + 2) → X × A)).map
        fun h ↦ h (Fin.last (t + 1)) := rfl
  rw [heq_step, integral_map hlast.aemeasurable (by simpa [heq_step] using hφ_m)]
  let κ : (Fin (t + 1) → X × A) → Measure (Fin (t + 2) → X × A) := fun h ↦
    (G.transition (h (Fin.last t)).1 (h (Fin.last t)).2 μ : Measure X).map
      fun y ↦ Fin.snoc (α := fun _ ↦ X × A) h (y, σ.step (t + 1) h y)
  have hκm : Measurable κ := measurable_snoc_step G μ σ t
  have hκp : ∀ h, IsProbabilityMeasure (κ h) := fun h ↦ by
    refine ⟨?_⟩
    have hsn : Measurable fun y : X ↦
        Fin.snoc (α := fun _ ↦ X × A) h (y, σ.step (t + 1) h y) := by
      refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]
        exact measurable_id.prodMk ((σ.measurable_step (t + 1)).comp
          (measurable_const.prodMk measurable_id))
      · simp only [Fin.snoc_castSucc]
        exact measurable_const
    rw [Measure.map_apply hsn MeasurableSet.univ, preimage_univ, measure_univ]
  have hf_m : Measurable fun h : Fin (t + 2) → X × A ↦ φ (h (Fin.last (t + 1))).1 :=
    φ.continuous.measurable.comp (measurable_fst.comp hlast)
  have heq_path : (historyPathLaw G μ σ (t + 1) : Measure (Fin (t + 2) → X × A)) =
      (historyPathLaw G μ σ t : Measure (Fin (t + 1) → X × A)).bind κ := rfl
  rw [heq_path, integral_bind_of_bounded (historyPathLaw G μ σ t : Measure (Fin (t + 1) → X × A)) κ
      hκm hκp hf_m (fun h ↦ hφ_bdd _)]
  let F : (X × A) → ℝ := fun p ↦ ∫ y, φ y ∂(G.transition p.1 p.2 μ : Measure X)
  have hF_cont : Continuous F := by
    let G0 : (X × A) → ProbabilityMeasure X := fun p ↦ G.transition p.1 p.2 μ
    have hG0 : Continuous G0 :=
      G.transition_continuous.comp (continuous_id.prodMk continuous_const)
    exact (ProbabilityMeasure.continuous_integral_continuousMap φ).comp hG0
  have hLHS_congr : ∀ h : Fin (t + 1) → X × A,
      (∫ h', φ (h' (Fin.last (t + 1))).1 ∂(κ h)) = F (h (Fin.last t)) := by
    intro h
    have hsnoc : Measurable fun y : X ↦
        Fin.snoc (α := fun _ ↦ X × A) h (y, σ.step (t + 1) h y) := by
      refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]
        exact measurable_id.prodMk ((σ.measurable_step (t + 1)).comp
          (measurable_const.prodMk measurable_id))
      · simp only [Fin.snoc_castSucc]
        exact measurable_const
    dsimp only [κ]
    rw [integral_map hsnoc.aemeasurable (hf_m).aestronglyMeasurable]
    simp [F]
  simp_rw [hLHS_congr]
  have hlast_t : Measurable fun h : Fin (t + 1) → X × A ↦ h (Fin.last t) :=
    measurable_pi_apply (Fin.last t)
  have heq_t : (historyStepLaw G μ σ t : Measure (X × A)) =
      (historyPathLaw G μ σ t : Measure (Fin (t + 1) → X × A)).map fun h ↦ h (Fin.last t) := rfl
  rw [heq_t, integral_map hlast_t.aemeasurable hF_cont.aestronglyMeasurable]

private theorem value_step_le_integral (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (σ : HistoryPolicy X A) (t : ℕ) :
    ∫ p, representativeValue G μ p.1 ∂(historyStepLaw G μ σ t : Measure (X × A)) ≤
      ∫ p, G.cost p.1 p.2 μ ∂(historyStepLaw G μ σ t : Measure (X × A)) +
        G.discount *
          ∫ p, representativeValue G μ p.1 ∂(historyStepLaw G μ σ (t + 1) : Measure (X × A)) := by
  rw [historyStepLaw_succ_integral G μ σ t (representativeValue G μ)]
  let V := representativeValue G μ
  let ρ := (historyStepLaw G μ σ t : Measure (X × A))
  have hiV : Integrable (fun p : X × A ↦ V p.1) ρ :=
    Integrable.of_bound (V.continuous.comp continuous_fst).aestronglyMeasurable ‖V‖
      (ae_of_all _ fun p ↦ ContinuousMap.norm_coe_le_norm V p.1)
  have hiC : Integrable (fun p : X × A ↦ G.cost p.1 p.2 μ) ρ := cost_integrable G μ _
  have hT_cont : Continuous fun p : X × A ↦ ∫ y, V y ∂(G.transition p.1 p.2 μ : Measure X) :=
    (ProbabilityMeasure.continuous_integral_continuousMap V).comp
      (G.transition_continuous.comp (continuous_id.prodMk continuous_const))
  have hiT : Integrable (fun p : X × A ↦
      G.discount * ∫ y, V y ∂(G.transition p.1 p.2 μ : Measure X)) ρ := by
    refine Integrable.of_bound (continuous_const.mul hT_cont).aestronglyMeasurable
      (G.discount * ‖V‖) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg G.discount_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ G.discount_nonneg
    calc
      |∫ y, V y ∂(G.transition p.1 p.2 μ : Measure X)|
          ≤ ∫ y, ‖V y‖ ∂(G.transition p.1 p.2 μ : Measure X) := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      _ ≤ ∫ _, ‖V‖ ∂(G.transition p.1 p.2 μ : Measure X) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
          (ae_of_all _ fun y ↦ ContinuousMap.norm_coe_le_norm V y)
      _ = ‖V‖ := by simp
  rw [← integral_const_mul, ← integral_add hiC hiT]
  exact integral_mono_ae hiV (hiC.add hiT) (ae_of_all _ fun p ↦
    representativeValue_le_bellmanQ G μ p.1 p.2)

/-- **Full-history Bellman optimality verification (`20.05`, `[carmona2018]`).**
Against any frozen mean field `μ`, the discounted representative-agent value bounds the normalized
expected return `historyReturn G μ σ` of EVERY measurable full-history strategy `σ`.
This differs from `[carmona2018]` by stating verification directly in discrete time over general
`HistoryPolicy X A` path laws on compact Polish spaces. -/
@[main_result, cite carmona2018 "Chapter 1–2 (Dynamic programming verification)"
    (relation := adapted)]
theorem bellman_verification_history (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    (σ : HistoryPolicy X A) :
    (1 - G.discount) * ∫ x, representativeValue G μ x ∂(G.init : Measure X) ≤
      historyReturn G μ σ := by
  let V := representativeValue G μ
  let cInt (t : ℕ) : ℝ := ∫ p, G.cost p.1 p.2 μ ∂(historyStepLaw G μ σ t : Measure (X × A))
  let vInt (t : ℕ) : ℝ := ∫ p, V p.1 ∂(historyStepLaw G μ σ t : Measure (X × A))
  have hv0 : vInt 0 = ∫ x, V x ∂(G.init : Measure X) := historyStepLaw_zero_integral G μ σ V
  have hstep : ∀ t : ℕ, G.discount ^ t * vInt t - G.discount ^ (t + 1) * vInt (t + 1) ≤
      G.discount ^ t * cInt t := fun t ↦ by
    have h1 := mul_le_mul_of_nonneg_left (value_step_le_integral G μ σ t)
      (pow_nonneg G.discount_nonneg t)
    rw [mul_add, ← mul_assoc, ← pow_succ] at h1
    dsimp only [cInt, vInt, V] at h1 ⊢
    linarith
  have hpart : ∀ N : ℕ, vInt 0 - G.discount ^ N * vInt N ≤
      ∑ t ∈ Finset.range N, G.discount ^ t * cInt t := by
    intro N
    have htel : ∑ t ∈ Finset.range N,
        (G.discount ^ t * vInt t - G.discount ^ (t + 1) * vInt (t + 1)) =
        vInt 0 - G.discount ^ N * vInt N := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [← htel]
    exact Finset.sum_le_sum fun t _ ↦ hstep t
  have hlim_v : Tendsto (fun N : ℕ ↦ G.discount ^ N * vInt N) atTop (𝓝 0) := by
    have hnorm : ∀ N : ℕ, |G.discount ^ N * vInt N| ≤ G.discount ^ N * ‖V‖ := fun N ↦ by
      rw [abs_mul, abs_of_nonneg (pow_nonneg G.discount_nonneg N)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg G.discount_nonneg N)
      calc
        |vInt N| ≤ ∫ p, ‖V p.1‖ ∂(historyStepLaw G μ σ N : Measure (X × A)) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖V‖ ∂(historyStepLaw G μ σ N : Measure (X × A)) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
            (ae_of_all _ fun p ↦ ContinuousMap.norm_coe_le_norm V p.1)
        _ = ‖V‖ := by simp
    have h0 : Tendsto (fun N : ℕ ↦ G.discount ^ N * ‖V‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one G.discount_nonneg
        G.discount_lt_one).mul_const ‖V‖
    exact squeeze_zero_norm (fun N ↦ by rw [Real.norm_eq_abs]; exact hnorm N) h0
  have hlim_lhs : Tendsto (fun N : ℕ ↦ vInt 0 - G.discount ^ N * vInt N) atTop (𝓝 (vInt 0)) := by
    simpa using tendsto_const_nhds.sub hlim_v
  have hsum : Summable fun t : ℕ ↦ G.discount ^ t * cInt t :=
    historyReturn_summable_of_bounded G μ σ
      (G.cost_continuous.comp (continuous_id.prodMk continuous_const))
  have hlim_rhs : Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, G.discount ^ t * cInt t) atTop
      (𝓝 (∑' t : ℕ, G.discount ^ t * cInt t)) := hsum.hasSum.tendsto_sum_nat
  have heq_tsum : vInt 0 ≤ ∑' t : ℕ, G.discount ^ t * cInt t :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hpart)
  rw [← hv0]
  exact mul_le_mul_of_nonneg_left heq_tsum (sub_nonneg.mpr G.discount_lt_one.le)

theorem historyStepLaw_stationary_integral (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    {π : X → A} (hπ : Measurable π) {f : X × A → ℝ} (hf : Measurable f)
    {C : ℝ} (hf_bdd : ∀ p, |f p| ≤ C) (t : ℕ) :
    ∫ p, f p ∂(historyStepLaw G μ (stationaryHistoryPolicy π hπ) t : Measure (X × A)) =
      ∫ p, f (p.1, π p.1)
        ∂(historyStepLaw G μ (stationaryHistoryPolicy π hπ) t : Measure (X × A)) := by
  let σ := stationaryHistoryPolicy π hπ
  have hfπ : Measurable fun p : X × A ↦ f (p.1, π p.1) :=
    hf.comp (measurable_fst.prodMk (hπ.comp measurable_fst))
  cases t with
  | zero =>
    let f0 : X → Fin 1 → X × A := fun x _ ↦ (x, π x)
    have hf0 : Measurable f0 := measurable_pi_iff.mpr fun _ ↦ measurable_id.prodMk hπ
    have hlast : Measurable fun h : Fin 1 → X × A ↦ h (Fin.last 0) :=
      measurable_pi_apply (Fin.last 0)
    have heq0 : (historyStepLaw G μ σ 0 : Measure (X × A)) =
        ((G.init : Measure X).map f0).map fun h ↦ h (Fin.last 0) := rfl
    rw [heq0,
      integral_map (φ := fun h : Fin 1 → X × A ↦ h (Fin.last 0)) hlast.aemeasurable
        (f := f) hf.aestronglyMeasurable,
      integral_map (φ := fun h : Fin 1 → X × A ↦ h (Fin.last 0)) hlast.aemeasurable
        (f := fun p : X × A ↦ f (p.1, π p.1)) hfπ.aestronglyMeasurable,
      integral_map (φ := f0) hf0.aemeasurable
        (f := fun h : Fin 1 → X × A ↦ f (h (Fin.last 0))) (hf.comp hlast).aestronglyMeasurable,
      integral_map (φ := f0) hf0.aemeasurable
        (f := fun h : Fin 1 → X × A ↦ f ((h (Fin.last 0)).1, π (h (Fin.last 0)).1))
        (hfπ.comp hlast).aestronglyMeasurable]
  | succ k =>
    have hlast : Measurable fun h : Fin (k + 2) → X × A ↦ h (Fin.last (k + 1)) :=
      measurable_pi_apply (Fin.last (k + 1))
    let κ : (Fin (k + 1) → X × A) → Measure (Fin (k + 2) → X × A) := fun h ↦
      (G.transition (h (Fin.last k)).1 (h (Fin.last k)).2 μ : Measure X).map
        fun y ↦ Fin.snoc (α := fun _ ↦ X × A) h (y, π y)
    have hκm : Measurable κ := measurable_snoc_step G μ σ k
    have hκp : ∀ h, IsProbabilityMeasure (κ h) := fun h ↦ by
      refine ⟨?_⟩
      have hsn : Measurable fun y : X ↦ Fin.snoc (α := fun _ ↦ X × A) h (y, π y) := by
        refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last]
          exact measurable_id.prodMk hπ
        · simp only [Fin.snoc_castSucc]
          exact measurable_const
      rw [Measure.map_apply hsn MeasurableSet.univ, preimage_univ, measure_univ]
    have heq_step : (historyStepLaw G μ σ (k + 1) : Measure (X × A)) =
        ((historyPathLaw G μ σ k : Measure (Fin (k + 1) → X × A)).bind κ).map
          fun h ↦ h (Fin.last (k + 1)) := rfl
    rw [heq_step,
      integral_map (φ := fun h : Fin (k + 2) → X × A ↦ h (Fin.last (k + 1)))
        hlast.aemeasurable (f := f) hf.aestronglyMeasurable,
      integral_map (φ := fun h : Fin (k + 2) → X × A ↦ h (Fin.last (k + 1)))
        hlast.aemeasurable (f := fun p : X × A ↦ f (p.1, π p.1)) hfπ.aestronglyMeasurable]
    rw [integral_bind_of_bounded _ κ hκm hκp
        (f := fun h : Fin (k + 2) → X × A ↦ f (h (Fin.last (k + 1)))) (hf.comp hlast)
        (fun _ ↦ hf_bdd _),
      integral_bind_of_bounded _ κ hκm hκp
        (f := fun h : Fin (k + 2) → X × A ↦
          f ((h (Fin.last (k + 1))).1, π (h (Fin.last (k + 1))).1)) (hfπ.comp hlast)
        (fun _ ↦ hf_bdd _)]
    refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
    have hsnoc : Measurable fun y : X ↦ Fin.snoc (α := fun _ ↦ X × A) h (y, π y) := by
      refine measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]
        exact measurable_id.prodMk hπ
      · simp only [Fin.snoc_castSucc]
        exact measurable_const
    dsimp only [κ]
    rw [integral_map (φ := fun y : X ↦ Fin.snoc (α := fun _ ↦ X × A) h (y, π y))
        hsnoc.aemeasurable (f := fun h' : Fin (k + 2) → X × A ↦ f (h' (Fin.last (k + 1))))
        (hf.comp hlast).aestronglyMeasurable,
      integral_map (φ := fun y : X ↦ Fin.snoc (α := fun _ ↦ X × A) h (y, π y))
        hsnoc.aemeasurable
        (f := fun h' : Fin (k + 2) → X × A ↦
          f ((h' (Fin.last (k + 1))).1, π (h' (Fin.last (k + 1))).1))
        (hfπ.comp hlast).aestronglyMeasurable]
    simp

theorem historyReturn_stationary_optimal_eq (G : ContinuousStateMFG X A) (μ : ProbabilityMeasure X)
    {π : X → A} (hπ : Measurable π)
    (hopt : ∀ x : X, bellmanQ G μ (representativeValue G μ) x (π x) = representativeValue G μ x) :
    historyReturn G μ (stationaryHistoryPolicy π hπ) =
      (1 - G.discount) * ∫ x, representativeValue G μ x ∂(G.init : Measure X) := by
  let σ := stationaryHistoryPolicy π hπ
  let V := representativeValue G μ
  let cInt (t : ℕ) : ℝ := ∫ p, G.cost p.1 p.2 μ ∂(historyStepLaw G μ σ t : Measure (X × A))
  let vInt (t : ℕ) : ℝ := ∫ p, V p.1 ∂(historyStepLaw G μ σ t : Measure (X × A))
  have hv0 : vInt 0 = ∫ x, V x ∂(G.init : Measure X) := historyStepLaw_zero_integral G μ σ V
  have hstep : ∀ t : ℕ, vInt t = cInt t + G.discount * vInt (t + 1) := by
    intro t
    dsimp only [vInt, cInt]
    have hV_eq : ∫ p, V p.1 ∂(historyStepLaw G μ σ t : Measure (X × A)) =
        ∫ p, bellmanQ G μ V p.1 (π p.1) ∂(historyStepLaw G μ σ t : Measure (X × A)) :=
      integral_congr_ae (ae_of_all _ fun p ↦ (hopt p.1).symm)
    have hbell_cont : Continuous fun p : X × A ↦ bellmanQ G μ V p.1 p.2 :=
      (bellmanQ_continuous G).comp
        (((continuous_fst.prodMk continuous_const).prodMk continuous_const).prodMk continuous_snd)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hbell_cont.continuousOn
    have hswap : ∫ p, bellmanQ G μ V p.1 (π p.1) ∂(historyStepLaw G μ σ t : Measure (X × A)) =
        ∫ p, bellmanQ G μ V p.1 p.2 ∂(historyStepLaw G μ σ t : Measure (X × A)) :=
      (historyStepLaw_stationary_integral G μ hπ hbell_cont.measurable
        (fun p ↦ by
          have hle := hB p (mem_univ p)
          rw [Real.norm_eq_abs] at hle
          exact hle) t).symm
    rw [hV_eq, hswap, historyStepLaw_succ_integral G μ σ t V]
    let ρ := (historyStepLaw G μ σ t : Measure (X × A))
    have hiC : Integrable (fun p : X × A ↦ G.cost p.1 p.2 μ) ρ := cost_integrable G μ _
    have hT_cont : Continuous fun p : X × A ↦ ∫ y, V y ∂(G.transition p.1 p.2 μ : Measure X) :=
      (ProbabilityMeasure.continuous_integral_continuousMap V).comp
        (G.transition_continuous.comp (continuous_id.prodMk continuous_const))
    have hiT : Integrable (fun p : X × A ↦
        G.discount * ∫ y, V y ∂(G.transition p.1 p.2 μ : Measure X)) ρ := by
      refine Integrable.of_bound (continuous_const.mul hT_cont).aestronglyMeasurable
        (G.discount * ‖V‖) (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg G.discount_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ G.discount_nonneg
      calc
        |∫ y, V y ∂(G.transition p.1 p.2 μ : Measure X)|
            ≤ ∫ y, ‖V y‖ ∂(G.transition p.1 p.2 μ : Measure X) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖V‖ ∂(G.transition p.1 p.2 μ : Measure X) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
            (ae_of_all _ fun y ↦ ContinuousMap.norm_coe_le_norm V y)
        _ = ‖V‖ := by simp
    dsimp only [bellmanQ]
    change ∫ p, (G.cost p.1 p.2 μ + G.discount * ∫ y, V y ∂(G.transition p.1 p.2 μ : Measure X))
        ∂ρ = ∫ p, G.cost p.1 p.2 μ ∂ρ +
          G.discount * ∫ p, (∫ y, V y ∂(G.transition p.1 p.2 μ : Measure X)) ∂ρ
    rw [integral_add hiC hiT, integral_const_mul]
  have hpart : ∀ N : ℕ, vInt 0 - G.discount ^ N * vInt N =
      ∑ t ∈ Finset.range N, G.discount ^ t * cInt t := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hk := hstep k
      have hk' := congrArg (fun r ↦ G.discount ^ k * r) hk
      dsimp only [vInt, cInt] at hk' ⊢
      rw [mul_add, ← mul_assoc, ← pow_succ] at hk'
      linarith [hk']
  have hlim_v : Tendsto (fun N : ℕ ↦ G.discount ^ N * vInt N) atTop (𝓝 0) := by
    have hnorm : ∀ N : ℕ, |G.discount ^ N * vInt N| ≤ G.discount ^ N * ‖V‖ := fun N ↦ by
      rw [abs_mul, abs_of_nonneg (pow_nonneg G.discount_nonneg N)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg G.discount_nonneg N)
      calc
        |vInt N| ≤ ∫ p, ‖V p.1‖ ∂(historyStepLaw G μ σ N : Measure (X × A)) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖V‖ ∂(historyStepLaw G μ σ N : Measure (X × A)) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
            (ae_of_all _ fun p ↦ ContinuousMap.norm_coe_le_norm V p.1)
        _ = ‖V‖ := by simp
    have h0 : Tendsto (fun N : ℕ ↦ G.discount ^ N * ‖V‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one G.discount_nonneg
        G.discount_lt_one).mul_const ‖V‖
    exact squeeze_zero_norm (fun N ↦ by rw [Real.norm_eq_abs]; exact hnorm N) h0
  have hlim_lhs : Tendsto (fun N : ℕ ↦ vInt 0 - G.discount ^ N * vInt N) atTop (𝓝 (vInt 0)) := by
    simpa using tendsto_const_nhds.sub hlim_v
  have hsum : Summable fun t : ℕ ↦ G.discount ^ t * cInt t :=
    historyReturn_summable_of_bounded G μ σ
      (G.cost_continuous.comp (continuous_id.prodMk continuous_const))
  have hlim_rhs : Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range N, G.discount ^ t * cInt t) atTop
      (𝓝 (∑' t : ℕ, G.discount ^ t * cInt t)) := hsum.hasSum.tendsto_sum_nat
  have heq_tsum : vInt 0 = ∑' t : ℕ, G.discount ^ t * cInt t :=
    tendsto_nhds_unique hlim_lhs (by simpa only [← hpart] using hlim_rhs)
  rw [historyReturn, ← heq_tsum, hv0]

end FullHistoryPolicies

end OptimizationDynamics.ContinuousMFG
