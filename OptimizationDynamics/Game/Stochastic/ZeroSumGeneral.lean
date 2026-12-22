/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.Bellman
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.SaddlePoint
import OptimizationDynamics.Foundations.Analysis.Convex.Minimax
import OptimizationDynamics.Game.StaticExistenceInfinite

/-!
# General measurable-state compact-metric zero-sum stochastic games (`17.17`–`17.19`)

This module extends the finite discounted zero-sum stochastic games in
`OptimizationDynamics.Game.Stochastic.ZeroSum` and `History` to **arbitrary measurable state
spaces `S`** (no topology assumed) and **arbitrary compact metric Borel action spaces `A, B`**:

* **`17.17` (`one_stage_sion_minimax`, `exists_one_stage_saddle`, `shapleyOperator`,
  `shapleyOperator_eq_sup_inf`):** At each state `s`, mixed-action payoff evaluation uses Sion's
  minimax theorem (`Minimax.sion_minimax`) on the weak-*
  compact convex embeddings of `ProbabilityMeasure A` and `ProbabilityMeasure B` in `WeakDual`.
  Reducing inner suprema/infima to pure actions yields Carathéodory–Berge continuity and
  measurability (`ParametricOptimization.measurable_minimumValue` / `measurable_maximumValue`) on
  the compact metrizable Polish space `ProbabilityMeasure A`, so `shapleyOperator` maps
  `BoundedMeasurable S` to `BoundedMeasurable S` (`[shapley1953]`, `[maitra1996]`).
* **`17.18` (`shapleyOperator_contracting`, `value`, `value_fixed`, `value_unique`,
  `shapley_value_iteration_tendsto`, `exists_measurable_stationary_bellman_saddle`):** Strict
  `discount`-contraction in the supremum norm on `BoundedMeasurable S`, unique fixed point
  `G.value`, geometric value-iteration convergence, and measurable optimal stationary Markov
  saddle kernels `(κA, κB)` extracted via `ParametricOptimization.exists_measurable_minimizer` /
  `exists_measurable_maximizer` and Portmanteau Giry-vs-Borel measurability (`[shapley1953]`,
  `[maitra1996]`).
* **`17.19` (`HistoryStrategy`, `historyValue`,
  `exists_measurable_stationary_saddle_against_history`, `zeroSum_stochastic_game_value_exists`):**
  For every initial probability measure `μ₀ : Measure S`, the constructed stationary Markov kernels
  attain `∫ G.value dμ₀` and guarantee opposite bounds against **every** full-history randomized
  behavioral opponent, yielding exact minimax value existence
  `⨅ σ, ⨆ τ, G.historyValue σ τ μ₀ = ⨆ τ, ⨅ σ, G.historyValue σ τ μ₀ = ∫ s, G.value s ∂μ₀`
  (`[maitra1996]`, `[shapley1953]`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology Preorder
open scoped BoundedContinuousFunction ENNReal NNReal

namespace OptimizationDynamics

section ProbabilityHelpers

/-- On a compact metric Borel space, the weak-convergence topology on `ProbabilityMeasure X` is
Polish (compact and metrizable, hence completely metrizable and separable). -/
private lemma polishSpace_probabilityMeasure {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] : PolishSpace (ProbabilityMeasure X) := by
  have : CompactSpace (ProbabilityMeasure X) := inferInstance
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) := inferInstance
  let : MetricSpace (ProbabilityMeasure X) := TopologicalSpace.metrizableSpaceMetric _
  have : CompleteSpace (ProbabilityMeasure X) := complete_of_compact
  have : SecondCountableTopology (ProbabilityMeasure X) := inferInstance
  exact ⟨⟩

/-- On a separable metric Borel space, the Giry σ-algebra on `ProbabilityMeasure X` is contained
in the Borel σ-algebra of convergence in distribution. -/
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

/-- Convert a Borel-measurable selector `S → ProbabilityMeasure X` into a Markov `Kernel S X`. -/
private noncomputable def kernelOfProbSelector {S X : Type*} [MeasurableSpace S]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : S → ProbabilityMeasure X)
    (hf : Measurable[inferInstance, borel (ProbabilityMeasure X)] f) : Kernel S X :=
  ⟨fun s ↦ (f s : Measure X), by
    have hle := probabilityMeasure_giry_le_borel (X := X)
    have hto : Measurable[borel (ProbabilityMeasure X), Measure.instMeasurableSpace]
        (fun η : ProbabilityMeasure X ↦ (η : Measure X)) :=
      (measurable_iff_comap_le.mpr le_rfl).mono hle le_rfl
    exact hto.comp hf⟩

private instance isMarkovKernel_kernelOfProbSelector {S X : Type*} [MeasurableSpace S]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : S → ProbabilityMeasure X)
    (hf : Measurable[inferInstance, borel (ProbabilityMeasure X)] f) :
    IsMarkovKernel (kernelOfProbSelector f hf) :=
  ⟨fun s ↦ (f s).prop⟩

/-- Convex combination of two probability measures as a `ProbabilityMeasure`. -/
private noncomputable def probMix {X : Type*} [MeasurableSpace X]
    (μ₁ μ₂ : ProbabilityMeasure X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    ProbabilityMeasure X :=
  ⟨ENNReal.ofReal s • (μ₁ : Measure X) + ENNReal.ofReal t • (μ₂ : Measure X), ⟨by
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hs ht, hst, ENNReal.ofReal_one]⟩⟩

private lemma integral_probMix {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ₁ μ₂ : ProbabilityMeasure X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(probMix μ₁ μ₂ hs ht hst : Measure X) =
      s * ∫ x, f x ∂(μ₁ : Measure X) + t * ∫ x, f x ∂(μ₂ : Measure X) := by
  change ∫ x, f x ∂(ENNReal.ofReal s • (μ₁ : Measure X) + ENNReal.ofReal t • (μ₂ : Measure X)) = _
  rw [integral_add_measure
        ((f.integrable (μ := (μ₁ : Measure X))).smul_measure ENNReal.ofReal_ne_top)
        ((f.integrable (μ := (μ₂ : Measure X))).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal ht]
  simp [smul_eq_mul]

/-- The image of `ProbabilityMeasure X` under `probToWeakDual` is convex. -/
private lemma convex_range_probToWeakDual {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    Convex ℝ (Game.probToWeakDual '' (Set.univ : Set (ProbabilityMeasure X))) := by
  rintro _ ⟨μ₁, -, rfl⟩ _ ⟨μ₂, -, rfl⟩ s t hs ht hst
  refine ⟨probMix μ₁ μ₂ hs ht hst, Set.mem_univ _, ?_⟩
  apply (WeakDual.toStrongDual_inj _ _).mp
  ext f
  change ∫ x, f x ∂(probMix μ₁ μ₂ hs ht hst : Measure X) =
    s * ∫ x, f x ∂(μ₁ : Measure X) + t * ∫ x, f x ∂(μ₂ : Measure X)
  exact integral_probMix μ₁ μ₂ hs ht hst f

/-- Pointwise Dirac probability measure. -/
private noncomputable def probDirac {X : Type*} [MeasurableSpace X] (x : X) :
    ProbabilityMeasure X :=
  ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩

/-- Joint continuity of `(μ, y) ↦ ∫ x, g (x, y) ∂μ` when `g` is continuous on compact `X × Y`. -/
private lemma continuous_integral_prob_param {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompactSpace Y]
    (g : C(X × Y, ℝ)) :
    Continuous (fun p : ProbabilityMeasure X × Y ↦ ∫ x, g (x, p.2) ∂(p.1 : Measure X)) := by
  let slice : Y → (X →ᵇ ℝ) := fun y ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ g (x, y), g.continuous.comp (by fun_prop)⟩
  have huc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  have hslice_cont : Continuous slice := by
    rw [Metric.continuous_iff]
    intro y₀ ε hε
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : ‖slice y - slice y₀‖ ≤ ε / 2 := by
      rw [BoundedContinuousFunction.norm_le (half_pos hε).le]
      intro x
      change |g (x, y) - g (x, y₀)| ≤ ε / 2
      have hd : dist (x, y) (x, y₀) < δ := by
        simpa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hy
      exact (Real.dist_eq _ _ ▸ (hδ_uc hd).le)
    linarith
  rw [continuous_iff_continuousAt]
  intro ⟨μ₀, y₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hμ_cont : Continuous (fun μ : ProbabilityMeasure X ↦ ∫ x, slice y₀ x ∂(μ : Measure X)) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (slice y₀)
  have hμ_ev : ∀ᶠ μ : ProbabilityMeasure X in 𝓝 μ₀,
      |∫ x, slice y₀ x ∂(μ : Measure X) - ∫ x, slice y₀ x ∂(μ₀ : Measure X)| < ε / 2 := by
    have ht := Metric.tendsto_nhds.mp (hμ_cont.tendsto μ₀) (ε / 2) (half_pos hε)
    simpa only [Real.dist_eq] using ht
  have hy_ev : ∀ᶠ y : Y in 𝓝 y₀, dist (slice y) (slice y₀) < ε / 2 :=
    Metric.tendsto_nhds.mp (hslice_cont.tendsto y₀) (ε / 2) (half_pos hε)
  rw [nhds_prod_eq]
  filter_upwards [hμ_ev.prod_mk hy_ev] with ⟨μ, y⟩ ⟨h2, hdy⟩
  have h1 : |∫ x, slice y x ∂(μ : Measure X) - ∫ x, slice y₀ x ∂(μ : Measure X)| < ε / 2 := by
    have hsub : ∫ x, slice y x ∂(μ : Measure X) - ∫ x, slice y₀ x ∂(μ : Measure X) =
        ∫ x, (slice y - slice y₀) x ∂(μ : Measure X) :=
      (integral_sub ((slice y).integrable _) ((slice y₀).integrable _)).symm
    rw [hsub]
    calc |∫ x, (slice y - slice y₀) x ∂(μ : Measure X)|
        = ‖∫ x, (slice y - slice y₀) x ∂(μ : Measure X)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖(slice y - slice y₀) x‖ ∂(μ : Measure X) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ‖slice y - slice y₀‖ ∂(μ : Measure X) :=
          integral_mono (((slice y - slice y₀).integrable _).norm) (integrable_const _)
            fun x ↦ BoundedContinuousFunction.norm_coe_le_norm _ x
      _ = ‖slice y - slice y₀‖ := by simp
      _ = dist (slice y) (slice y₀) := (dist_eq_norm _ _).symm
      _ < ε / 2 := hdy
  change dist (∫ x, slice y x ∂(μ : Measure X)) (∫ x, slice y₀ x ∂(μ₀ : Measure X)) < ε
  rw [Real.dist_eq]
  calc |∫ x, slice y x ∂(μ : Measure X) - ∫ x, slice y₀ x ∂(μ₀ : Measure X)|
      ≤ |∫ x, slice y x ∂(μ : Measure X) - ∫ x, slice y₀ x ∂(μ : Measure X)| +
          |∫ x, slice y₀ x ∂(μ : Measure X) - ∫ x, slice y₀ x ∂(μ₀ : Measure X)| :=
        abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Pure-action attainment of the supremum of an integral over `ProbabilityMeasure X`. -/
private lemma iSup_prob_integral_eq_maximumValue {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (g : C(X, ℝ)) :
    (⨆ ν : ProbabilityMeasure X, ∫ x, g x ∂(ν : Measure X)) =
      ParametricOptimization.maximumValue (fun _ : Unit ↦ Set.univ) (fun p ↦ g p.2) () := by
  have : Nonempty (ProbabilityMeasure X) := ⟨probDirac (Classical.arbitrary X)⟩
  let M := ParametricOptimization.maximumValue (fun _ : Unit ↦ Set.univ) (fun p ↦ g p.2) ()
  have hg_cont : ContinuousOn (fun p : Unit × X ↦ g p.2) {p | p.2 ∈ (Set.univ : Set X)} :=
    (g.continuous.comp continuous_snd).continuousOn
  have hle : ∀ x : X, g x ≤ M := fun x ↦
    ParametricOptimization.le_maximumValue (fun _ : Unit ↦ Set.univ) (fun p ↦ g p.2)
      isCompact_univ hg_cont (Set.mem_univ x)
  have hbdd : BddAbove (range fun ν : ProbabilityMeasure X ↦ ∫ x, g x ∂(ν : Measure X)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨ν, rfl⟩
    calc ∫ x, g x ∂(ν : Measure X) ≤ ∫ _, M ∂(ν : Measure X) :=
          integral_mono (g.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace g)) (integrable_const M) hle
      _ = M := by simp
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun ν ↦ ?_
    calc ∫ x, g x ∂(ν : Measure X) ≤ ∫ _, M ∂(ν : Measure X) :=
          integral_mono (g.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace g)) (integrable_const M) hle
      _ = M := by simp
  · obtain ⟨x₀, -, hx₀⟩ :=
      ParametricOptimization.exists_maximumValue (fun _ : Unit ↦ Set.univ) (fun p ↦ g p.2)
        isCompact_univ Set.univ_nonempty hg_cont
    have hdir : ∫ x, g x ∂(probDirac x₀ : Measure X) = g x₀ := integral_dirac g x₀
    calc M = g x₀ := hx₀.symm
      _ = ∫ x, g x ∂(probDirac x₀ : Measure X) := hdir.symm
      _ ≤ ⨆ ν : ProbabilityMeasure X, ∫ x, g x ∂(ν : Measure X) := le_ciSup hbdd (probDirac x₀)

end ProbabilityHelpers

/-- A general discounted zero-sum stochastic game on an arbitrary measurable state space `S` and
compact metric Borel action spaces `A, B`. The first player minimizes and the second player
maximizes the common expected discounted cost. -/
structure GeneralZeroSumGame (S A B : Type*) [MeasurableSpace S]
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty B] where
  /-- Underlying joint-action discounted MDP (fixed compact action space `A × B`). -/
  jointModel : GeneralMDP S (A × B)
  /-- Full action space is admissible at every state. -/
  admissible_eq_univ : ∀ s, jointModel.admissible s = Set.univ
  /-- Cost is jointly continuous in `(a, b)` for each state `s` (Carathéodory). -/
  continuous_cost_right : ∀ s, Continuous (jointModel.cost s)
  /-- Transition kernel is setwise continuous in the joint action `(a, b)`. -/
  setwiseContinuous_transition : jointModel.SetwiseContinuousInAction

namespace GeneralZeroSumGame

variable {S A B : Type*} [MeasurableSpace S]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty B]

/-- Construct a `GeneralZeroSumGame` from a controlled Markov process, bounded jointly measurable
Carathéodory cost, setwise-continuous kernel, and strict discount `γ < 1`. -/
def ofCompact (P : ControlledMarkovProcess S (A × B)) (cost : S → A × B → ℝ)
    (hm : Measurable (Function.uncurry cost)) (hb : ∃ C : ℝ, ∀ s ab, |cost s ab| ≤ C)
    (hcc : ∀ s, Continuous (cost s))
    (hker : ∀ (v : BoundedMeasurable S) (s : S),
      Continuous (fun ab : A × B ↦ ∫ s', v s' ∂P.transition (s, ab)))
    (discount : NNReal) (hγ : discount < 1) : GeneralZeroSumGame S A B where
  jointModel := GeneralMDP.ofCompactAction P cost hm hb discount hγ
  admissible_eq_univ _ := rfl
  continuous_cost_right := hcc
  setwiseContinuous_transition := hker

variable (G : GeneralZeroSumGame S A B)

/-- Continuous one-stage action-value map `(a, b) ↦ Q_v(s, a, b)` at state `s`. -/
noncomputable def stagePayoffCont (v : BoundedMeasurable S) (s : S) : C(A × B, ℝ) :=
  ⟨fun ab ↦ G.jointModel.actionValue v s ab,
    G.jointModel.continuous_actionValue_right G.continuous_cost_right
      G.setwiseContinuous_transition v s⟩

@[simp] theorem stagePayoffCont_apply (v : BoundedMeasurable S) (s : S) (a : A) (b : B) :
    G.stagePayoffCont v s (a, b) = G.jointModel.actionValue v s (a, b) := rfl

/-- Expected one-stage payoff under independent mixed actions `(μ, ν) ∈ Δ(A) × Δ(B)`. -/
noncomputable def mixedPayoff (v : BoundedMeasurable S) (s : S)
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) : ℝ :=
  ∫ a, (∫ b, G.jointModel.actionValue v s (a, b) ∂(ν : Measure B)) ∂(μ : Measure A)

/-- Fubini symmetry of `mixedPayoff`. -/
theorem mixedPayoff_eq_swap (v : BoundedMeasurable S) (s : S)
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) :
    G.mixedPayoff v s μ ν =
      ∫ b, (∫ a, G.jointModel.actionValue v s (a, b) ∂(μ : Measure A)) ∂(ν : Measure B) := by
  have hint : Integrable (fun ab : A × B ↦ G.stagePayoffCont v s ab)
      ((μ : Measure A).prod (ν : Measure B)) :=
    (G.stagePayoffCont v s).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact integral_integral_swap hint

/-- Monotonicity of `mixedPayoff` in the continuation value `v`. -/
theorem mixedPayoff_mono {v w : BoundedMeasurable S} (hvw : v ≤ w) (s : S)
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) :
    G.mixedPayoff v s μ ν ≤ G.mixedPayoff w s μ ν := by
  have hpt : ∀ a b, G.jointModel.actionValue v s (a, b) ≤ G.jointModel.actionValue w s (a, b) :=
    fun a b ↦ by
      simp only [GeneralMDP.actionValue]
      have h1 : ∫ s', v s' ∂G.jointModel.transition (s, (a, b)) ≤
          ∫ s', w s' ∂G.jointModel.transition (s, (a, b)) :=
        integral_mono (v.integrable _) (w.integrable _) hvw
      linarith [mul_le_mul_of_nonneg_left h1 G.jointModel.discount_nonneg]
  have hi_in : ∀ (u : BoundedMeasurable S) (a : A),
      Integrable (fun b : B ↦ G.jointModel.actionValue u s (a, b)) (ν : Measure B) := fun u a ↦
    ((G.stagePayoffCont u s).continuous.comp (continuous_const.prodMk continuous_id))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_out : ∀ u : BoundedMeasurable S,
      Integrable (fun a : A ↦ ∫ b, G.jointModel.actionValue u s (a, b) ∂(ν : Measure B))
        (μ : Measure A) := fun u ↦
    (continuous_integral_prob_param ((G.stagePayoffCont u s).comp
      ⟨Prod.swap, continuous_swap⟩) |>.comp (continuous_const.prodMk continuous_id))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact integral_mono (hi_out v) (hi_out w) fun a ↦
    integral_mono (hi_in v a) (hi_in w a) fun b ↦ hpt a b

/-- Uniform Lipschitz bound on `mixedPayoff` in the supremum norm on `BoundedMeasurable S`. -/
theorem abs_mixedPayoff_sub_le (v w : BoundedMeasurable S) (s : S)
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) :
    |G.mixedPayoff v s μ ν - G.mixedPayoff w s μ ν| ≤ G.jointModel.discount * ‖v - w‖ := by
  have hi_in : ∀ (u : BoundedMeasurable S) (a : A),
      Integrable (fun b : B ↦ G.jointModel.actionValue u s (a, b)) (ν : Measure B) := fun u a ↦
    ((G.stagePayoffCont u s).continuous.comp (continuous_const.prodMk continuous_id))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_out : ∀ u : BoundedMeasurable S,
      Integrable (fun a : A ↦ ∫ b, G.jointModel.actionValue u s (a, b) ∂(ν : Measure B))
        (μ : Measure A) := fun u ↦
    (continuous_integral_prob_param ((G.stagePayoffCont u s).comp
      ⟨Prod.swap, continuous_swap⟩) |>.comp (continuous_const.prodMk continuous_id))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : G.mixedPayoff v s μ ν - G.mixedPayoff w s μ ν =
      ∫ a, (∫ b, (G.jointModel.actionValue v s (a, b) -
        G.jointModel.actionValue w s (a, b)) ∂(ν : Measure B)) ∂(μ : Measure A) := by
    rw [mixedPayoff, mixedPayoff, ← integral_sub (hi_out v) (hi_out w)]
    exact integral_congr_ae (ae_of_all _ fun a ↦ (integral_sub (hi_in v a) (hi_in w a)).symm)
  rw [hsub]
  calc |∫ a, (∫ b, (G.jointModel.actionValue v s (a, b) -
          G.jointModel.actionValue w s (a, b)) ∂(ν : Measure B)) ∂(μ : Measure A)|
      = ‖∫ a, (∫ b, (G.jointModel.actionValue v s (a, b) -
          G.jointModel.actionValue w s (a, b)) ∂(ν : Measure B)) ∂(μ : Measure A)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ a, ‖∫ b, (G.jointModel.actionValue v s (a, b) -
          G.jointModel.actionValue w s (a, b)) ∂(ν : Measure B)‖ ∂(μ : Measure A) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _, (G.jointModel.discount : ℝ) * ‖v - w‖ ∂(μ : Measure A) := by
        refine integral_mono (((hi_out v).sub (hi_out w)).congr
          (ae_of_all _ fun a ↦ (integral_sub (hi_in v a) (hi_in w a)).symm)).norm
          (integrable_const _) fun a ↦ ?_
        calc ‖∫ b, (G.jointModel.actionValue v s (a, b) -
                G.jointModel.actionValue w s (a, b)) ∂(ν : Measure B)‖
            ≤ ∫ b, ‖G.jointModel.actionValue v s (a, b) -
                G.jointModel.actionValue w s (a, b)‖ ∂(ν : Measure B) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _, (G.jointModel.discount : ℝ) * ‖v - w‖ ∂(ν : Measure B) :=
              integral_mono ((hi_in v a).sub (hi_in w a)).norm (integrable_const _)
                fun b ↦ G.jointModel.abs_actionValue_sub_le v w s (a, b)
          _ = G.jointModel.discount * ‖v - w‖ := by simp
    _ = G.jointModel.discount * ‖v - w‖ := by simp

/-- Continuity of `mixedPayoff` in the minimizing player's mixed action `μ`. -/
theorem continuous_mixedPayoff_left (v : BoundedMeasurable S) (s : S)
    (ν : ProbabilityMeasure B) : Continuous (fun μ ↦ G.mixedPayoff v s μ ν) := by
  let h : A →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun a ↦ ∫ b, G.jointModel.actionValue v s (a, b) ∂(ν : Measure B),
      continuous_integral_prob_param ((G.stagePayoffCont v s).comp
        ⟨Prod.swap, continuous_swap⟩) |>.comp (continuous_const.prodMk continuous_id)⟩
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction h

/-- Continuity of `mixedPayoff` in the maximizing player's mixed action `ν`. -/
theorem continuous_mixedPayoff_right (v : BoundedMeasurable S) (s : S)
    (μ : ProbabilityMeasure A) : Continuous (fun ν ↦ G.mixedPayoff v s μ ν) := by
  have heq : (fun ν : ProbabilityMeasure B ↦ G.mixedPayoff v s μ ν) =
      fun ν : ProbabilityMeasure B ↦
        ∫ b, (∫ a, G.jointModel.actionValue v s (a, b) ∂(μ : Measure A)) ∂(ν : Measure B) :=
    funext (G.mixedPayoff_eq_swap v s μ)
  rw [heq]
  let h : B →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun b ↦ ∫ a, G.jointModel.actionValue v s (a, b) ∂(μ : Measure A),
      continuous_integral_prob_param (G.stagePayoffCont v s)
        |>.comp (continuous_const.prodMk continuous_id)⟩
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction h

/-- Linearity of `mixedPayoff` in the minimizing player's mixed action `μ`. -/
private lemma mixedPayoff_probMix_left (v : BoundedMeasurable S) (s : S)
    (μ₁ μ₂ : ProbabilityMeasure A) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (ν : ProbabilityMeasure B) :
    G.mixedPayoff v s (probMix μ₁ μ₂ hp hq hpq) ν =
      p * G.mixedPayoff v s μ₁ ν + q * G.mixedPayoff v s μ₂ ν := by
  let h : A →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun a ↦ ∫ b, G.jointModel.actionValue v s (a, b) ∂(ν : Measure B),
      continuous_integral_prob_param ((G.stagePayoffCont v s).comp
        ⟨Prod.swap, continuous_swap⟩) |>.comp (continuous_const.prodMk continuous_id)⟩
  exact integral_probMix μ₁ μ₂ hp hq hpq h

/-- Linearity of `mixedPayoff` in the maximizing player's mixed action `ν`. -/
private lemma mixedPayoff_probMix_right (v : BoundedMeasurable S) (s : S)
    (μ : ProbabilityMeasure A)
    (ν₁ ν₂ : ProbabilityMeasure B) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    G.mixedPayoff v s μ (probMix ν₁ ν₂ hp hq hpq) =
      p * G.mixedPayoff v s μ ν₁ + q * G.mixedPayoff v s μ ν₂ := by
  rw [G.mixedPayoff_eq_swap, G.mixedPayoff_eq_swap, G.mixedPayoff_eq_swap]
  let h : B →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun b ↦ ∫ a, G.jointModel.actionValue v s (a, b) ∂(μ : Measure A),
      continuous_integral_prob_param (G.stagePayoffCont v s)
        |>.comp (continuous_const.prodMk continuous_id)⟩
  exact integral_probMix ν₁ ν₂ hp hq hpq h

/-- Shared weak-* Sion setup for a fixed state `s` and continuation value `v`. -/
private lemma one_stage_sion_setup (v : BoundedMeasurable S) (s : S) :
    let SA : Set (WeakDual ℝ (A →ᵇ ℝ)) :=
      Game.probToWeakDual '' (Set.univ : Set (ProbabilityMeasure A))
    let SB : Set (WeakDual ℝ (B →ᵇ ℝ)) :=
      Game.probToWeakDual '' (Set.univ : Set (ProbabilityMeasure B))
    ∃ Φ : WeakDual ℝ (A →ᵇ ℝ) → WeakDual ℝ (B →ᵇ ℝ) → ℝ,
      SA.Nonempty ∧ IsCompact SA ∧ Convex ℝ SA ∧
      SB.Nonempty ∧ IsCompact SB ∧ Convex ℝ SB ∧
      (∀ μ ν, Φ (Game.probToWeakDual μ) (Game.probToWeakDual ν) = G.mixedPayoff v s μ ν) ∧
      (∀ wB ∈ SB, LowerSemicontinuousOn (fun wA ↦ Φ wA wB) SA) ∧
      (∀ wB ∈ SB, QuasiconvexOn ℝ SA (fun wA ↦ Φ wA wB)) ∧
      (∀ wA ∈ SA, UpperSemicontinuousOn (fun wB ↦ Φ wA wB) SB) ∧
      (∀ wA ∈ SA, QuasiconcaveOn ℝ SB (fun wB ↦ Φ wA wB)) := by
  classical
  let WA := WeakDual ℝ (A →ᵇ ℝ)
  let WB := WeakDual ℝ (B →ᵇ ℝ)
  let SA : Set WA := Game.probToWeakDual '' (Set.univ : Set (ProbabilityMeasure A))
  let SB : Set WB := Game.probToWeakDual '' (Set.univ : Set (ProbabilityMeasure B))
  have hSA_comp : IsCompact SA := isCompact_univ.image Game.continuous_probToWeakDual
  have hSB_comp : IsCompact SB := isCompact_univ.image Game.continuous_probToWeakDual
  have hSA_conv : Convex ℝ SA := convex_range_probToWeakDual
  have hSB_conv : Convex ℝ SB := convex_range_probToWeakDual
  have hSA_ne : SA.Nonempty :=
    ⟨Game.probToWeakDual (probDirac (Classical.arbitrary A)), probDirac _, Set.mem_univ _, rfl⟩
  have hSB_ne : SB.Nonempty :=
    ⟨Game.probToWeakDual (probDirac (Classical.arbitrary B)), probDirac _, Set.mem_univ _, rfl⟩
  let invA : WA → ProbabilityMeasure A := fun w ↦
    if h : ∃ μ : ProbabilityMeasure A, Game.probToWeakDual μ = w then h.choose
    else probDirac (Classical.arbitrary A)
  let invB : WB → ProbabilityMeasure B := fun w ↦
    if h : ∃ ν : ProbabilityMeasure B, Game.probToWeakDual ν = w then h.choose
    else probDirac (Classical.arbitrary B)
  have hinvA : ∀ μ : ProbabilityMeasure A, invA (Game.probToWeakDual μ) = μ := fun μ ↦ by
    have hex : ∃ μ' : ProbabilityMeasure A, Game.probToWeakDual μ' = Game.probToWeakDual μ :=
      ⟨μ, rfl⟩
    change (if h : ∃ μ' : ProbabilityMeasure A, Game.probToWeakDual μ' = Game.probToWeakDual μ
      then h.choose else _) = μ
    rw [dite_eq_left hex]
    exact Game.probToWeakDual_injective hex.choose_spec
  have hinvB : ∀ ν : ProbabilityMeasure B, invB (Game.probToWeakDual ν) = ν := fun ν ↦ by
    have hex : ∃ ν' : ProbabilityMeasure B, Game.probToWeakDual ν' = Game.probToWeakDual ν :=
      ⟨ν, rfl⟩
    change (if h : ∃ ν' : ProbabilityMeasure B, Game.probToWeakDual ν' = Game.probToWeakDual ν
      then h.choose else _) = ν
    rw [dite_eq_left hex]
    exact Game.probToWeakDual_injective hex.choose_spec
  let Φ : WA → WB → ℝ := fun wA wB ↦ G.mixedPayoff v s (invA wA) (invB wB)
  have hΦ_eval : ∀ (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B),
      Φ (Game.probToWeakDual μ) (Game.probToWeakDual ν) = G.mixedPayoff v s μ ν := fun μ ν ↦ by
    dsimp only [Φ]
    rw [hinvA, hinvB]
  have hmix_eq_A : ∀ {μ₁ μ₂ : ProbabilityMeasure A} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
      (hpq : p + q = 1), p • Game.probToWeakDual μ₁ + q • Game.probToWeakDual μ₂ =
        Game.probToWeakDual (probMix μ₁ μ₂ hp hq hpq) := fun hp hq hpq ↦ by
    apply (WeakDual.toStrongDual_inj _ _).mp
    ext f
    exact (integral_probMix _ _ hp hq hpq f).symm
  have hmix_eq_B : ∀ {ν₁ ν₂ : ProbabilityMeasure B} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
      (hpq : p + q = 1), p • Game.probToWeakDual ν₁ + q • Game.probToWeakDual ν₂ =
        Game.probToWeakDual (probMix ν₁ ν₂ hp hq hpq) := fun hp hq hpq ↦ by
    apply (WeakDual.toStrongDual_inj _ _).mp
    ext f
    exact (integral_probMix _ _ hp hq hpq f).symm
  have hcont_left : ∀ ν : ProbabilityMeasure B,
      ContinuousOn (fun wA : WA ↦ Φ wA (Game.probToWeakDual ν)) SA := fun ν ↦ by
    let h : A →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun a ↦ ∫ b, G.jointModel.actionValue v s (a, b) ∂(ν : Measure B),
        continuous_integral_prob_param ((G.stagePayoffCont v s).comp
          ⟨Prod.swap, continuous_swap⟩) |>.comp (continuous_const.prodMk continuous_id)⟩
    refine (WeakDual.eval_continuous h).continuousOn.congr ?_
    rintro _ ⟨μ, -, rfl⟩
    dsimp only
    rw [hΦ_eval, mixedPayoff, Game.probToWeakDual_apply]
    rfl
  have hcont_right : ∀ μ : ProbabilityMeasure A,
      ContinuousOn (fun wB : WB ↦ Φ (Game.probToWeakDual μ) wB) SB := fun μ ↦ by
    let h : B →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun b ↦ ∫ a, G.jointModel.actionValue v s (a, b) ∂(μ : Measure A),
        continuous_integral_prob_param (G.stagePayoffCont v s)
          |>.comp (continuous_const.prodMk continuous_id)⟩
    refine (WeakDual.eval_continuous h).continuousOn.congr ?_
    rintro _ ⟨ν, -, rfl⟩
    dsimp only
    rw [hΦ_eval, G.mixedPayoff_eq_swap, Game.probToWeakDual_apply]
    rfl
  refine ⟨Φ, hSA_ne, hSA_comp, hSA_conv, hSB_ne, hSB_comp, hSB_conv, hΦ_eval, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨ν, -, rfl⟩; exact (hcont_left ν).lowerSemicontinuousOn
  · rintro _ ⟨ν, -, rfl⟩
    refine ConvexOn.quasiconvexOn ⟨hSA_conv, ?_⟩
    rintro _ ⟨μ₁, -, rfl⟩ _ ⟨μ₂, -, rfl⟩ p q hp hq hpq
    dsimp only
    rw [hmix_eq_A hp hq hpq, hΦ_eval, hΦ_eval, hΦ_eval]
    exact (G.mixedPayoff_probMix_left v s μ₁ μ₂ hp hq hpq ν).le
  · rintro _ ⟨μ, -, rfl⟩; exact (hcont_right μ).upperSemicontinuousOn
  · rintro _ ⟨μ, -, rfl⟩
    refine ConcaveOn.quasiconcaveOn ⟨hSB_conv, ?_⟩
    rintro _ ⟨ν₁, -, rfl⟩ _ ⟨ν₂, -, rfl⟩ p q hp hq hpq
    dsimp only
    rw [hmix_eq_B hp hq hpq, hΦ_eval, hΦ_eval, hΦ_eval]
    exact (G.mixedPayoff_probMix_right v s μ ν₁ ν₂ hp hq hpq).ge

/-- **One-stage Sion minimax duality on compact metric action spaces (`17.17`, [shapley1953],
[maitra1996]).** At every state `s` and continuation value `v : BoundedMeasurable S`, the mixed
minimax value equals the mixed maximin value over `ProbabilityMeasure A × ProbabilityMeasure B`.
This differs from [shapley1953] by using `Minimax.sion_minimax` on weak-* compact convex
embeddings of probability measures over arbitrary compact metric action spaces `A, B`. -/
@[main_result, cite maitra1996 "Chapter 4, measurable compact-action stochastic games"
  (relation := adapted)]
theorem one_stage_sion_minimax (v : BoundedMeasurable S) (s : S) :
    (⨅ μ : ProbabilityMeasure A, ⨆ ν : ProbabilityMeasure B,
      (G.mixedPayoff v s μ ν : EReal)) =
    ⨆ ν : ProbabilityMeasure B, ⨅ μ : ProbabilityMeasure A,
      (G.mixedPayoff v s μ ν : EReal) := by
  let SA : Set (WeakDual ℝ (A →ᵇ ℝ)) :=
    Game.probToWeakDual '' (Set.univ : Set (ProbabilityMeasure A))
  let SB : Set (WeakDual ℝ (B →ᵇ ℝ)) :=
    Game.probToWeakDual '' (Set.univ : Set (ProbabilityMeasure B))
  obtain ⟨Φ, hSA_ne, hSA_comp, hSA_conv, _, _, hSB_conv, hΦ_eval, hlsc, hqc, husc, hqcc⟩ :=
    G.one_stage_sion_setup v s
  have hmin : (⨅ wA ∈ SA, ⨆ wB ∈ SB, (Φ wA wB : EReal)) =
      ⨆ wB ∈ SB, ⨅ wA ∈ SA, (Φ wA wB : EReal) :=
    Minimax.sion_minimax (s := SA) (t := SB) (f := Φ)
      hSA_ne hSA_comp hSA_conv hSB_conv hlsc hqc husc hqcc
  have hlhs : (⨅ wA ∈ SA, ⨆ wB ∈ SB, (Φ wA wB : EReal)) =
      ⨅ μ : ProbabilityMeasure A, ⨆ ν : ProbabilityMeasure B, (G.mixedPayoff v s μ ν : EReal) := by
    rw [iInf_image]; simp only [Set.mem_univ, iInf_pos]
    congr 1; funext μ
    rw [iSup_image]; simp only [Set.mem_univ, iSup_pos, hΦ_eval]
  have hrhs : (⨆ wB ∈ SB, ⨅ wA ∈ SA, (Φ wA wB : EReal)) =
      ⨆ ν : ProbabilityMeasure B, ⨅ μ : ProbabilityMeasure A, (G.mixedPayoff v s μ ν : EReal) := by
    rw [iSup_image]; simp only [Set.mem_univ, iSup_pos]
    congr 1; funext ν
    rw [iInf_image]; simp only [Set.mem_univ, iInf_pos, hΦ_eval]
  rw [← hlhs, ← hrhs]
  exact hmin

/-- Worst-case one-stage value for the minimizer playing mixed action `μ` at state `s`:
`sup_{ν ∈ Δ(B)} K_v(s, μ, ν) = sup_{b ∈ B} ∫_A Q_v(s, a, b) dμ(a)`. -/
noncomputable def upperValue (v : BoundedMeasurable S) (s : S)
    (μ : ProbabilityMeasure A) : ℝ :=
  ParametricOptimization.maximumValue (fun _ : S ↦ Set.univ)
    (fun p : S × B ↦ ∫ a, G.jointModel.actionValue v p.1 (a, p.2) ∂(μ : Measure A)) s

/-- Worst-case one-stage value for the maximizer playing mixed action `ν` at state `s`:
`inf_{μ ∈ Δ(A)} K_v(s, μ, ν) = inf_{a ∈ A} ∫_B Q_v(s, a, b) dν(b)`. -/
noncomputable def lowerValue (v : BoundedMeasurable S) (s : S)
    (ν : ProbabilityMeasure B) : ℝ :=
  ParametricOptimization.minimumValue (fun _ : S ↦ Set.univ)
    (fun p : S × A ↦ ∫ b, G.jointModel.actionValue v p.1 (p.2, b) ∂(ν : Measure B)) s

theorem upperValue_eq_iSup_mixed (v : BoundedMeasurable S) (s : S)
    (μ : ProbabilityMeasure A) :
    G.upperValue v s μ = ⨆ ν : ProbabilityMeasure B, G.mixedPayoff v s μ ν := by
  let g : C(B, ℝ) := ⟨fun b ↦ ∫ a, G.jointModel.actionValue v s (a, b) ∂(μ : Measure A),
    continuous_integral_prob_param (G.stagePayoffCont v s)
      |>.comp (continuous_const.prodMk continuous_id)⟩
  have h1 := iSup_prob_integral_eq_maximumValue g
  have h2 : (fun ν : ProbabilityMeasure B ↦ ∫ b, g b ∂(ν : Measure B)) =
      fun ν ↦ G.mixedPayoff v s μ ν := funext fun ν ↦ (G.mixedPayoff_eq_swap v s μ ν).symm
  rw [h2] at h1
  exact h1.symm

theorem lowerValue_eq_iInf_mixed (v : BoundedMeasurable S) (s : S)
    (ν : ProbabilityMeasure B) :
    G.lowerValue v s ν = ⨅ μ : ProbabilityMeasure A, G.mixedPayoff v s μ ν := by
  have : Nonempty (ProbabilityMeasure A) := ⟨probDirac (Classical.arbitrary A)⟩
  let g : C(A, ℝ) := ⟨fun a ↦ -(∫ b, G.jointModel.actionValue v s (a, b) ∂(ν : Measure B)),
    (continuous_integral_prob_param ((G.stagePayoffCont v s).comp
      ⟨Prod.swap, continuous_swap⟩) |>.comp (continuous_const.prodMk continuous_id)).neg⟩
  have h1 := iSup_prob_integral_eq_maximumValue g
  have hbd_lo : BddBelow (range fun μ : ProbabilityMeasure A ↦ G.mixedPayoff v s μ ν) := by
    refine ⟨-(G.jointModel.costBound + G.jointModel.discount * ‖v‖), ?_⟩
    rintro _ ⟨μ', rfl⟩
    have hi_in : ∀ a : A, Integrable (fun b : B ↦ G.jointModel.actionValue v s (a, b))
        (ν : Measure B) := fun a ↦
      ((G.stagePayoffCont v s).continuous.comp (continuous_const.prodMk continuous_id))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_out : Integrable (fun a : A ↦ ∫ b, G.jointModel.actionValue v s (a, b) ∂(ν : Measure B))
        (μ' : Measure A) :=
      (continuous_integral_prob_param ((G.stagePayoffCont v s).comp
        ⟨Prod.swap, continuous_swap⟩) |>.comp (continuous_const.prodMk continuous_id))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc -(G.jointModel.costBound + G.jointModel.discount * ‖v‖)
        = ∫ _, -(G.jointModel.costBound + G.jointModel.discount * ‖v‖) ∂(μ' : Measure A) := by
            simp
      _ ≤ G.mixedPayoff v s μ' ν :=
          integral_mono (integrable_const _) hi_out fun a ↦
            (by simp : -(G.jointModel.costBound + G.jointModel.discount * ‖v‖) =
              ∫ _, -(G.jointModel.costBound + G.jointModel.discount * ‖v‖) ∂(ν : Measure B))
              |>.trans_le (integral_mono (integrable_const _) (hi_in a) fun b ↦
                (abs_le.mp (G.jointModel.abs_actionValue_le v s (a, b))).1)
  have hneg : (⨆ μ : ProbabilityMeasure A, ∫ a, g a ∂(μ : Measure A)) =
      -(⨅ μ : ProbabilityMeasure A, G.mixedPayoff v s μ ν) := by
    have : (fun μ : ProbabilityMeasure A ↦ ∫ a, g a ∂(μ : Measure A)) =
        fun μ ↦ -(G.mixedPayoff v s μ ν) := funext fun μ ↦ by
      change ∫ a, -(∫ b, G.jointModel.actionValue v s (a, b) ∂(ν : Measure B)) ∂(μ : Measure A) = _
      exact integral_neg _
    rw [this]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun μ ↦ neg_le_neg (ciInf_le hbd_lo μ)
    · rw [neg_le]
      have hbd_up : BddAbove (range fun μ : ProbabilityMeasure A ↦ -(G.mixedPayoff v s μ ν)) :=
        let ⟨M, hM⟩ := hbd_lo; ⟨-M, by rintro _ ⟨μ, rfl⟩; exact neg_le_neg (hM ⟨μ, rfl⟩)⟩
      exact le_ciInf fun μ ↦ neg_le.mp (le_ciSup hbd_up μ)
  have hmax : ParametricOptimization.maximumValue (fun _ : Unit ↦ Set.univ) (fun p ↦ g p.2) () =
      -(G.lowerValue v s ν) := by
    simp only [ParametricOptimization.maximumValue, lowerValue,
      ParametricOptimization.minimumValue]
    congr 2
    ext y
    refine exists_congr fun y₁ ↦ and_congr_right fun _ ↦ ?_
    change -(-(∫ b, G.jointModel.actionValue v s (y₁, b) ∂(ν : Measure B))) = y ↔ _
    rw [neg_neg]
  linarith [h1, hneg, hmax]

theorem mixedPayoff_le_upperValue (v : BoundedMeasurable S) (s : S)
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) :
    G.mixedPayoff v s μ ν ≤ G.upperValue v s μ := by
  rw [G.upperValue_eq_iSup_mixed]
  refine le_ciSup ?_ ν
  refine ⟨G.jointModel.costBound + G.jointModel.discount * ‖v‖, ?_⟩
  rintro _ ⟨ν', rfl⟩
  have hbd : ∀ a b, G.jointModel.actionValue v s (a, b) ≤
      G.jointModel.costBound + G.jointModel.discount * ‖v‖ := fun a b ↦
    (abs_le.mp (G.jointModel.abs_actionValue_le v s (a, b))).2
  have hi_in : ∀ a : A, Integrable (fun b : B ↦ G.jointModel.actionValue v s (a, b))
      (ν' : Measure B) := fun a ↦
    ((G.stagePayoffCont v s).continuous.comp (continuous_const.prodMk continuous_id))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_out : Integrable (fun a : A ↦ ∫ b, G.jointModel.actionValue v s (a, b) ∂(ν' : Measure B))
      (μ : Measure A) :=
    (continuous_integral_prob_param ((G.stagePayoffCont v s).comp
      ⟨Prod.swap, continuous_swap⟩) |>.comp (continuous_const.prodMk continuous_id))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc G.mixedPayoff v s μ ν'
      ≤ ∫ _, G.jointModel.costBound + G.jointModel.discount * ‖v‖ ∂(μ : Measure A) :=
        integral_mono hi_out (integrable_const _) fun a ↦
          (integral_mono (hi_in a) (integrable_const _) fun b ↦ hbd a b).trans_eq (by simp)
    _ = _ := by simp

theorem lowerValue_le_mixedPayoff (v : BoundedMeasurable S) (s : S)
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) :
    G.lowerValue v s ν ≤ G.mixedPayoff v s μ ν := by
  rw [G.lowerValue_eq_iInf_mixed]
  refine ciInf_le ?_ μ
  refine ⟨-(G.jointModel.costBound + G.jointModel.discount * ‖v‖), ?_⟩
  rintro _ ⟨μ', rfl⟩
  have hbd : ∀ a b, -(G.jointModel.costBound + G.jointModel.discount * ‖v‖) ≤
      G.jointModel.actionValue v s (a, b) := fun a b ↦
    (abs_le.mp (G.jointModel.abs_actionValue_le v s (a, b))).1
  have hi_in : ∀ a : A, Integrable (fun b : B ↦ G.jointModel.actionValue v s (a, b))
      (ν : Measure B) := fun a ↦
    ((G.stagePayoffCont v s).continuous.comp (continuous_const.prodMk continuous_id))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi_out : Integrable (fun a : A ↦ ∫ b, G.jointModel.actionValue v s (a, b) ∂(ν : Measure B))
      (μ' : Measure A) :=
    (continuous_integral_prob_param ((G.stagePayoffCont v s).comp
      ⟨Prod.swap, continuous_swap⟩) |>.comp (continuous_const.prodMk continuous_id))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc -(G.jointModel.costBound + G.jointModel.discount * ‖v‖)
      = ∫ _, -(G.jointModel.costBound + G.jointModel.discount * ‖v‖) ∂(μ' : Measure A) := by simp
    _ ≤ G.mixedPayoff v s μ' ν :=
        integral_mono (integrable_const _) hi_out fun a ↦
          (by simp : -(G.jointModel.costBound + G.jointModel.discount * ‖v‖) =
            ∫ _, -(G.jointModel.costBound + G.jointModel.discount * ‖v‖) ∂(ν : Measure B))
            |>.trans_le (integral_mono (integrable_const _) (hi_in a) fun b ↦ hbd a b)

theorem measurable_upperValue (v : BoundedMeasurable S) (μ : ProbabilityMeasure A) :
    Measurable (fun s ↦ G.upperValue v s μ) := by
  have : PolishSpace B := inferInstance
  let := TopologicalSpace.upgradeIsCompletelyMetrizable B
  refine ParametricOptimization.measurable_maximumValue
    (M := fun _ : S ↦ (Set.univ : Set B))
    (F := fun s b ↦ ∫ a, G.jointModel.actionValue v s (a, b) ∂(μ : Measure A))
    (fun _ ↦ isCompact_univ) (fun _ ↦ Set.univ_nonempty)
    (Correspondence.isEffrosMeasurable_const Set.univ) ?_ ?_
  · intro b
    have hjoint : Measurable (Function.uncurry fun s a ↦ G.jointModel.actionValue v s (a, b)) := by
      have hm1 : Measurable (Function.uncurry fun s a ↦ G.jointModel.cost s (a, b)) :=
        G.jointModel.measurable_cost.comp
          (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
      have hm2 : Measurable (fun p : S × (A × B) ↦
          ∫ s', v s' ∂G.jointModel.transition p) :=
        ((v.stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × (A × B)))).integral_kernel_prod_right'
            (κ := G.jointModel.transition)).measurable
      exact hm1.add ((hm2.comp
        (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).const_mul _)
    exact (hjoint.stronglyMeasurable.integral_prod_right).measurable
  · intro s
    exact continuous_integral_prob_param (G.stagePayoffCont v s)
      |>.comp (continuous_const.prodMk continuous_id)

theorem measurable_lowerValue (v : BoundedMeasurable S) (ν : ProbabilityMeasure B) :
    Measurable (fun s ↦ G.lowerValue v s ν) := by
  have : PolishSpace A := inferInstance
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  refine ParametricOptimization.measurable_minimumValue
    (M := fun _ : S ↦ (Set.univ : Set A))
    (F := fun s a ↦ ∫ b, G.jointModel.actionValue v s (a, b) ∂(ν : Measure B))
    (fun _ ↦ isCompact_univ) (fun _ ↦ Set.univ_nonempty)
    (Correspondence.isEffrosMeasurable_const Set.univ) ?_ ?_
  · intro a
    have hjoint : Measurable (Function.uncurry fun s b ↦ G.jointModel.actionValue v s (a, b)) := by
      have hm1 : Measurable (Function.uncurry fun s b ↦ G.jointModel.cost s (a, b)) :=
        G.jointModel.measurable_cost.comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
      have hm2 : Measurable (fun p : S × (A × B) ↦
          ∫ s', v s' ∂G.jointModel.transition p) :=
        ((v.stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × (A × B)))).integral_kernel_prod_right'
            (κ := G.jointModel.transition)).measurable
      exact hm1.add ((hm2.comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).const_mul _)
    exact (hjoint.stronglyMeasurable.integral_prod_right).measurable
  · intro s
    exact continuous_integral_prob_param ((G.stagePayoffCont v s).comp
      ⟨Prod.swap, continuous_swap⟩) |>.comp (continuous_const.prodMk continuous_id)

theorem continuous_upperValue (v : BoundedMeasurable S) (s : S) :
    Continuous (G.upperValue v s) := by
  refine ParametricOptimization.berge_continuous_maximumValue
    (K := fun _ : ProbabilityMeasure A ↦ (Set.univ : Set B))
    (f := fun p : ProbabilityMeasure A × B ↦
      ∫ a, G.jointModel.actionValue v s (a, p.2) ∂(p.1 : Measure A))
    (fun _ ↦ isCompact_univ) (fun _ ↦ Set.univ_nonempty)
    (upperHemicontinuous_iff_forall_isOpen.mpr fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h)
    (lowerHemicontinuous_iff_isOpen_inter_nonempty.mpr fun U _ ↦ by
      by_cases h : (U : Set B).Nonempty
      · simp [Set.univ_inter, h]
      · simp [Set.univ_inter, h]) ?_
  have hcont : Continuous (fun p : ProbabilityMeasure A × B ↦
      ∫ a, G.jointModel.actionValue v s (a, p.2) ∂(p.1 : Measure A)) :=
    continuous_integral_prob_param (G.stagePayoffCont v s)
  exact hcont.continuousOn

theorem continuous_lowerValue (v : BoundedMeasurable S) (s : S) :
    Continuous (G.lowerValue v s) := by
  refine ParametricOptimization.berge_continuous_minimumValue
    (K := fun _ : ProbabilityMeasure B ↦ (Set.univ : Set A))
    (f := fun p : ProbabilityMeasure B × A ↦
      ∫ b, G.jointModel.actionValue v s (p.2, b) ∂(p.1 : Measure B))
    (fun _ ↦ isCompact_univ) (fun _ ↦ Set.univ_nonempty)
    (upperHemicontinuous_iff_forall_isOpen.mpr fun _ _ _ h ↦ Eventually.of_forall fun _ ↦ h)
    (lowerHemicontinuous_iff_isOpen_inter_nonempty.mpr fun U _ ↦ by
      by_cases h : (U : Set A).Nonempty
      · simp [Set.univ_inter, h]
      · simp [Set.univ_inter, h]) ?_
  have hcont : Continuous (fun p : ProbabilityMeasure B × A ↦
      ∫ b, G.jointModel.actionValue v s (p.2, b) ∂(p.1 : Measure B)) :=
    continuous_integral_prob_param ((G.stagePayoffCont v s).comp ⟨Prod.swap, continuous_swap⟩)
  exact hcont.continuousOn

/-- **Attained one-stage mixed saddle point (`17.17`, [shapley1953], [maitra1996]).** At every
state `s`, there exists a pair `(μ*, ν*) ∈ Δ(A) × Δ(B)` satisfying the saddle inequalities for
`G.mixedPayoff v s`. This differs from [shapley1953] by combining `one_stage_sion_minimax` with
compactness of `ProbabilityMeasure A` and `ProbabilityMeasure B` and Berge continuity. -/
@[main_result, cite maitra1996 "Chapter 4, attained saddle points for compact action sets"
  (relation := adapted)]
theorem exists_one_stage_saddle (v : BoundedMeasurable S) (s : S) :
    ∃ (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B),
      IsSaddlePointOn Set.univ Set.univ (G.mixedPayoff v s) μ ν := by
  have : Nonempty (ProbabilityMeasure A) := ⟨probDirac (Classical.arbitrary A)⟩
  have : Nonempty (ProbabilityMeasure B) := ⟨probDirac (Classical.arbitrary B)⟩
  obtain ⟨μ₀, -, hμ₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (G.continuous_upperValue v s).continuousOn
  obtain ⟨ν₀, -, hν₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (G.continuous_lowerValue v s).continuousOn
  have hup_le : (G.upperValue v s μ₀ : EReal) ≤
      ⨅ μ : ProbabilityMeasure A, ⨆ ν : ProbabilityMeasure B, (G.mixedPayoff v s μ ν : EReal) := by
    refine le_iInf fun μ ↦ ?_
    obtain ⟨ν, -, hν⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (G.continuous_mixedPayoff_right v s μ).continuousOn
    have hμ_eq : G.upperValue v s μ = G.mixedPayoff v s μ ν := by
      rw [G.upperValue_eq_iSup_mixed]
      exact le_antisymm (ciSup_le fun ν' ↦ hν (Set.mem_univ ν'))
        (G.upperValue_eq_iSup_mixed v s μ ▸ G.mixedPayoff_le_upperValue v s μ ν)
    have hle : G.upperValue v s μ₀ ≤ G.mixedPayoff v s μ ν :=
      (hμ₀ (Set.mem_univ μ)).trans_eq hμ_eq
    exact (EReal.coe_le_coe_iff.mpr hle).trans
      (le_iSup (fun ν' ↦ (G.mixedPayoff v s μ ν' : EReal)) ν)
  have hlo_ge : (⨆ ν : ProbabilityMeasure B, ⨅ μ : ProbabilityMeasure A,
      (G.mixedPayoff v s μ ν : EReal)) ≤ (G.lowerValue v s ν₀ : EReal) := by
    refine iSup_le fun ν ↦ ?_
    obtain ⟨μ, -, hμ⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (G.continuous_mixedPayoff_left v s ν).continuousOn
    have hν_eq : G.lowerValue v s ν = G.mixedPayoff v s μ ν := by
      rw [G.lowerValue_eq_iInf_mixed]
      exact le_antisymm (G.lowerValue_eq_iInf_mixed v s ν ▸ G.lowerValue_le_mixedPayoff v s μ ν)
        (le_ciInf fun μ' ↦ hμ (Set.mem_univ μ'))
    have hle : G.mixedPayoff v s μ ν ≤ G.lowerValue v s ν₀ :=
      hν_eq.symm.trans_le (hν₀ (Set.mem_univ ν))
    exact (iInf_le (fun μ' ↦ (G.mixedPayoff v s μ' ν : EReal)) μ).trans
      (EReal.coe_le_coe_iff.mpr hle)
  have hle_real : G.upperValue v s μ₀ ≤ G.lowerValue v s ν₀ :=
    EReal.coe_le_coe_iff.mp (hup_le.trans ((G.one_stage_sion_minimax v s).trans_le hlo_ge))
  have heq : G.upperValue v s μ₀ = G.lowerValue v s ν₀ :=
    le_antisymm hle_real ((G.lowerValue_le_mixedPayoff v s μ₀ ν₀).trans
      (G.mixedPayoff_le_upperValue v s μ₀ ν₀))
  refine ⟨μ₀, ν₀, fun μ' _ ν' _ ↦ ?_⟩
  exact (G.mixedPayoff_le_upperValue v s μ₀ ν').trans
    (heq.trans_le (G.lowerValue_le_mixedPayoff v s μ' ν₀))

/-- Pointwise value of the Shapley minimax operator at state `s`. -/
noncomputable def shapleyFun (v : BoundedMeasurable S) (s : S) : ℝ :=
  ParametricOptimization.minimumValue (fun _ : S ↦ Set.univ)
    (fun p : S × ProbabilityMeasure A ↦ G.upperValue v p.1 p.2) s

/-- At every state `s`, `shapleyFun v s` equals the saddle value of any attained one-stage
saddle point `(μ, ν)`. -/
theorem shapleyFun_eq_of_saddle (v : BoundedMeasurable S) (s : S)
    {μ : ProbabilityMeasure A} {ν : ProbabilityMeasure B}
    (hsad : IsSaddlePointOn Set.univ Set.univ (G.mixedPayoff v s) μ ν) :
    G.shapleyFun v s = G.mixedPayoff v s μ ν := by
  have hup_eq : G.upperValue v s μ = G.mixedPayoff v s μ ν := by
    have : Nonempty (ProbabilityMeasure B) := ⟨ν⟩
    refine le_antisymm ?_ (G.mixedPayoff_le_upperValue v s μ ν)
    rw [G.upperValue_eq_iSup_mixed]
    refine ciSup_le fun ν' ↦ hsad μ (Set.mem_univ μ) ν' (Set.mem_univ ν')
  have hle_all : ∀ μ' : ProbabilityMeasure A, G.mixedPayoff v s μ ν ≤ G.upperValue v s μ' :=
    fun μ' ↦ (hsad μ' (Set.mem_univ μ') ν (Set.mem_univ ν)).trans
      (G.mixedPayoff_le_upperValue v s μ' ν)
  exact (show IsLeast ((fun μ' ↦ G.upperValue v s μ') '' Set.univ) (G.mixedPayoff v s μ ν) from
    ⟨⟨μ, Set.mem_univ μ, hup_eq⟩, by rintro _ ⟨μ', -, rfl⟩; exact hle_all μ'⟩).csInf_eq

/-- **Measurable Shapley minimax operator on `BoundedMeasurable S` (`17.17`, [shapley1953],
[maitra1996]).** Uses `ParametricOptimization.measurable_minimumValue` on the compact metrizable
Polish space `ProbabilityMeasure A`. -/
noncomputable def shapleyOperator (v : BoundedMeasurable S) : BoundedMeasurable S where
  toFun := G.shapleyFun v
  measurable_toFun := by
    have : Nonempty (ProbabilityMeasure A) := ⟨probDirac (Classical.arbitrary A)⟩
    have : PolishSpace (ProbabilityMeasure A) := polishSpace_probabilityMeasure
    let : MeasurableSpace (ProbabilityMeasure A) := borel (ProbabilityMeasure A)
    have : BorelSpace (ProbabilityMeasure A) := ⟨rfl⟩
    let := TopologicalSpace.upgradeIsCompletelyMetrizable (ProbabilityMeasure A)
    exact ParametricOptimization.measurable_minimumValue
      (M := fun _ : S ↦ (Set.univ : Set (ProbabilityMeasure A)))
      (F := fun s μ ↦ G.upperValue v s μ)
      (fun _ ↦ isCompact_univ) (fun _ ↦ Set.univ_nonempty)
      (Correspondence.isEffrosMeasurable_const Set.univ)
      (G.measurable_upperValue v) (G.continuous_upperValue v)
  exists_bound := by
    refine ⟨G.jointModel.costBound + G.jointModel.discount * ‖v‖, fun s ↦ ?_⟩
    obtain ⟨μ, ν, hsad⟩ := G.exists_one_stage_saddle v s
    rw [G.shapleyFun_eq_of_saddle v s hsad]
    have hbd := G.abs_mixedPayoff_sub_le v 0 s μ ν
    have h0 : |G.mixedPayoff 0 s μ ν| ≤ G.jointModel.costBound := by
      have hi_in : ∀ a : A,
          Integrable (fun b : B ↦ G.jointModel.actionValue (0 : BoundedMeasurable S) s (a, b))
            (ν : Measure B) := fun a ↦
        ((G.stagePayoffCont 0 s).continuous.comp (continuous_const.prodMk continuous_id))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi_out : Integrable
          (fun a : A ↦ ∫ b, G.jointModel.actionValue (0 : BoundedMeasurable S) s (a, b)
            ∂(ν : Measure B)) (μ : Measure A) :=
        (continuous_integral_prob_param ((G.stagePayoffCont 0 s).comp
          ⟨Prod.swap, continuous_swap⟩) |>.comp (continuous_const.prodMk continuous_id))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc |G.mixedPayoff 0 s μ ν|
          = ‖∫ a, (∫ b, G.jointModel.actionValue (0 : BoundedMeasurable S) s (a, b)
              ∂(ν : Measure B)) ∂(μ : Measure A)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ a, ‖∫ b, G.jointModel.actionValue (0 : BoundedMeasurable S) s (a, b)
              ∂(ν : Measure B)‖ ∂(μ : Measure A) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, G.jointModel.costBound ∂(μ : Measure A) :=
            integral_mono hi_out.norm (integrable_const _) fun a ↦
              (norm_integral_le_integral_norm _).trans
                ((integral_mono (hi_in a).norm (integrable_const _) fun b ↦ by
                  simpa [GeneralMDP.actionValue] using G.jointModel.abs_cost_le_costBound s (a, b))
                  |>.trans_eq (by simp))
        _ = G.jointModel.costBound := by simp
    have hsub0 : ‖v - 0‖ = ‖v‖ := by simp
    rw [hsub0] at hbd
    calc |G.mixedPayoff v s μ ν|
        ≤ |G.mixedPayoff v s μ ν - G.mixedPayoff 0 s μ ν| + |G.mixedPayoff 0 s μ ν| := by
          simpa [sub_add_cancel] using abs_add_le
            (G.mixedPayoff v s μ ν - G.mixedPayoff 0 s μ ν) (G.mixedPayoff 0 s μ ν)
      _ ≤ G.jointModel.discount * ‖v‖ + G.jointModel.costBound := add_le_add hbd h0
      _ = G.jointModel.costBound + G.jointModel.discount * ‖v‖ := add_comm _ _

@[simp] theorem shapleyOperator_apply (v : BoundedMeasurable S) (s : S) :
    G.shapleyOperator v s = G.shapleyFun v s := rfl

/-- Exact minimax duality for the measurable Shapley operator: `inf_μ sup_ν = sup_ν inf_μ`. -/
theorem shapleyOperator_eq_sup_inf (v : BoundedMeasurable S) (s : S) :
    G.shapleyOperator v s =
      ParametricOptimization.maximumValue (fun _ : S ↦ Set.univ)
        (fun p : S × ProbabilityMeasure B ↦ G.lowerValue v p.1 p.2) s := by
  have : Nonempty (ProbabilityMeasure A) := ⟨probDirac (Classical.arbitrary A)⟩
  obtain ⟨μ, ν, hsad⟩ := G.exists_one_stage_saddle v s
  rw [shapleyOperator_apply, G.shapleyFun_eq_of_saddle v s hsad]
  have hlo_eq : G.lowerValue v s ν = G.mixedPayoff v s μ ν := by
    refine le_antisymm (G.lowerValue_le_mixedPayoff v s μ ν) ?_
    rw [G.lowerValue_eq_iInf_mixed]
    refine le_ciInf fun μ' ↦ hsad μ' (Set.mem_univ μ') ν (Set.mem_univ ν)
  have hge_all : ∀ ν' : ProbabilityMeasure B, G.lowerValue v s ν' ≤ G.mixedPayoff v s μ ν :=
    fun ν' ↦ (G.lowerValue_le_mixedPayoff v s μ ν').trans
      (hsad μ (Set.mem_univ μ) ν' (Set.mem_univ ν'))
  change G.mixedPayoff v s μ ν = -sInf ((fun ν' ↦ -G.lowerValue v s ν') '' Set.univ)
  have hleast : IsLeast ((fun ν' ↦ -G.lowerValue v s ν') '' Set.univ) (-G.mixedPayoff v s μ ν) :=
    ⟨⟨ν, Set.mem_univ ν, by dsimp only; rw [hlo_eq]⟩,
      by rintro _ ⟨ν', -, rfl⟩; exact neg_le_neg (hge_all ν')⟩
  rw [hleast.csInf_eq, neg_neg]

/-- Monotonicity of the general Shapley operator on `BoundedMeasurable S`. -/
theorem shapleyOperator_mono : Monotone G.shapleyOperator := by
  intro v w hvw s
  obtain ⟨μv, νv, hsadv⟩ := G.exists_one_stage_saddle v s
  obtain ⟨μw, νw, hsadw⟩ := G.exists_one_stage_saddle w s
  rw [shapleyOperator_apply, G.shapleyFun_eq_of_saddle v s hsadv,
    shapleyOperator_apply, G.shapleyFun_eq_of_saddle w s hsadw]
  calc G.mixedPayoff v s μv νv
      ≤ G.mixedPayoff v s μw νv := hsadv μw (Set.mem_univ _) νv (Set.mem_univ _)
    _ ≤ G.mixedPayoff w s μw νv := G.mixedPayoff_mono hvw s μw νv
    _ ≤ G.mixedPayoff w s μw νw := hsadw μw (Set.mem_univ _) νv (Set.mem_univ _)

/-- **Shapley contraction theorem on bounded measurable functions (`17.18`, [shapley1953],
[maitra1996]).** On an arbitrary measurable state space `S` and compact metric Borel action spaces
`A, B`, `G.shapleyOperator` is a strict `G.jointModel.discount`-contraction on the Banach space
`BoundedMeasurable S`. This differs from [shapley1953] by working on an arbitrary measurable state
space with compact metric action spaces rather than finite state and action sets. -/
@[main_result, cite shapley1953 "Discounted stochastic-game operator" (relation := adapted)]
theorem shapleyOperator_contracting :
    ContractingWith G.jointModel.discount G.shapleyOperator := by
  refine ⟨G.jointModel.discount_lt_one, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm (a := v) (b := w),
    BoundedMeasurable.dist_le_iff
      (mul_nonneg G.jointModel.discount_nonneg (norm_nonneg (v - w)))]
  intro s
  obtain ⟨μv, νv, hsadv⟩ := G.exists_one_stage_saddle v s
  obtain ⟨μw, νw, hsadw⟩ := G.exists_one_stage_saddle w s
  rw [shapleyOperator_apply, G.shapleyFun_eq_of_saddle v s hsadv,
    shapleyOperator_apply, G.shapleyFun_eq_of_saddle w s hsadw, abs_sub_le_iff]
  constructor
  · have h1 := hsadv μw (Set.mem_univ _) νv (Set.mem_univ _)
    have h2 := hsadw μw (Set.mem_univ _) νv (Set.mem_univ _)
    have h3 := (abs_sub_le_iff.mp (G.abs_mixedPayoff_sub_le v w s μw νv)).1
    linarith
  · have h1 := hsadw μv (Set.mem_univ _) νw (Set.mem_univ _)
    have h2 := hsadv μv (Set.mem_univ _) νw (Set.mem_univ _)
    have h3 := (abs_sub_le_iff.mp (G.abs_mixedPayoff_sub_le v w s μv νw)).2
    linarith

/-- The unique bounded measurable fixed point of the general Shapley operator. -/
noncomputable def value : BoundedMeasurable S :=
  G.shapleyOperator_contracting.fixedPoint G.shapleyOperator

theorem value_fixed : G.shapleyOperator G.value = G.value :=
  G.shapleyOperator_contracting.fixedPoint_isFixedPt

theorem value_unique {v : BoundedMeasurable S} (h : G.shapleyOperator v = v) : v = G.value :=
  G.shapleyOperator_contracting.fixedPoint_unique h

/-- **Geometric convergence of Shapley value iteration (`17.18`, [shapley1953], [maitra1996]).**
Iterating `G.shapleyOperator` from any `v₀ : BoundedMeasurable S` converges uniformly to `G.value`
at rate `‖T^[n] v₀ - G.value‖ ≤ γ^n ‖v₀ - G.value‖`. This differs from [shapley1953] by working in
the supremum-norm Banach space `BoundedMeasurable S` over arbitrary measurable state spaces. -/
@[main_result, cite maitra1996 "Chapter 4, value iteration for zero-sum stochastic games"
  (relation := adapted)]
theorem shapley_value_iteration_tendsto (v₀ : BoundedMeasurable S) :
    (∀ n : ℕ, ‖G.shapleyOperator^[n] v₀ - G.value‖ ≤
      (G.jointModel.discount : ℝ) ^ n * ‖v₀ - G.value‖) ∧
    Tendsto (fun n : ℕ ↦ G.shapleyOperator^[n] v₀) atTop (𝓝 G.value) := by
  refine ⟨fun n ↦ ?_, G.shapleyOperator_contracting.tendsto_iterate_fixedPoint v₀⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ‖G.shapleyOperator (G.shapleyOperator^[n] v₀) - G.shapleyOperator G.value‖ ≤
        G.jointModel.discount * ‖G.shapleyOperator^[n] v₀ - G.value‖ := by
      simpa [dist_eq_norm] using
        G.shapleyOperator_contracting.toLipschitzWith.dist_le_mul
          (G.shapleyOperator^[n] v₀) G.value
    rw [Function.iterate_succ_apply', pow_succ]
    calc ‖G.shapleyOperator (G.shapleyOperator^[n] v₀) - G.value‖
        = ‖G.shapleyOperator (G.shapleyOperator^[n] v₀) - G.shapleyOperator G.value‖ := by
          rw [G.value_fixed]
      _ ≤ G.jointModel.discount * ‖G.shapleyOperator^[n] v₀ - G.value‖ := hstep
      _ ≤ G.jointModel.discount * ((G.jointModel.discount : ℝ) ^ n * ‖v₀ - G.value‖) :=
          mul_le_mul_of_nonneg_left ih G.jointModel.discount_nonneg
      _ = (G.jointModel.discount : ℝ) ^ n * G.jointModel.discount * ‖v₀ - G.value‖ := by ring

/-- **Existence of measurable stationary Markov Bellman saddle kernels (`17.18`, [shapley1953],
[maitra1996]).** Using measurable Berge selection on the compact metrizable Polish spaces
`ProbabilityMeasure A` and `ProbabilityMeasure B` together with Portmanteau measurability, there
exist Markov kernels `κA : Kernel S A` and `κB : Kernel S B` such that at every state `s : S`,
`(κA s, κB s)` is an exact mixed saddle point of `G.mixedPayoff G.value s` with value `G.value s`.
This differs from [shapley1953] by constructing Borel-measurable Markov kernels over arbitrary
measurable state spaces and compact metric action spaces. -/
@[main_result, cite maitra1996 "Theorem 4.3.2, measurable stationary optimal strategies"
  (relation := adapted)]
theorem exists_measurable_stationary_bellman_saddle :
    ∃ (κA : Kernel S A) (κB : Kernel S B) (_ : IsMarkovKernel κA) (_ : IsMarkovKernel κB),
      ∀ s : S,
        (∀ ν : ProbabilityMeasure B,
          ∫ a, (∫ b, G.jointModel.actionValue G.value s (a, b) ∂(ν : Measure B)) ∂κA s ≤
            G.value s) ∧
        (∀ μ : ProbabilityMeasure A,
          G.value s ≤
            ∫ b, (∫ a, G.jointModel.actionValue G.value s (a, b) ∂(μ : Measure A)) ∂κB s) := by
  have : Nonempty (ProbabilityMeasure A) := ⟨probDirac (Classical.arbitrary A)⟩
  have : Nonempty (ProbabilityMeasure B) := ⟨probDirac (Classical.arbitrary B)⟩
  have : PolishSpace (ProbabilityMeasure A) := polishSpace_probabilityMeasure
  have : PolishSpace (ProbabilityMeasure B) := polishSpace_probabilityMeasure
  let mPA : MeasurableSpace (ProbabilityMeasure A) := borel (ProbabilityMeasure A)
  let mPB : MeasurableSpace (ProbabilityMeasure B) := borel (ProbabilityMeasure B)
  have : BorelSpace (ProbabilityMeasure A) := ⟨rfl⟩
  have : BorelSpace (ProbabilityMeasure B) := ⟨rfl⟩
  obtain ⟨fA, hfA_m, hfA_mem⟩ := by
    letI := TopologicalSpace.upgradeIsCompletelyMetrizable (ProbabilityMeasure A)
    exact ParametricOptimization.exists_measurable_minimizer
      (M := fun _ : S ↦ (Set.univ : Set (ProbabilityMeasure A)))
      (F := fun s μ ↦ G.upperValue G.value s μ)
      (fun _ ↦ isCompact_univ) (fun _ ↦ Set.univ_nonempty)
      (Correspondence.isEffrosMeasurable_const Set.univ)
      (G.measurable_upperValue G.value) (G.continuous_upperValue G.value)
  obtain ⟨fB, hfB_m, hfB_mem⟩ := by
    letI := TopologicalSpace.upgradeIsCompletelyMetrizable (ProbabilityMeasure B)
    exact ParametricOptimization.exists_measurable_maximizer
      (M := fun _ : S ↦ (Set.univ : Set (ProbabilityMeasure B)))
      (F := fun s ν ↦ G.lowerValue G.value s ν)
      (fun _ ↦ isCompact_univ) (fun _ ↦ Set.univ_nonempty)
      (Correspondence.isEffrosMeasurable_const Set.univ)
      (G.measurable_lowerValue G.value) (G.continuous_lowerValue G.value)
  refine ⟨kernelOfProbSelector fA hfA_m, kernelOfProbSelector fB hfB_m,
    inferInstance, inferInstance, fun s ↦ ⟨fun ν ↦ ?_, fun μ ↦ ?_⟩⟩
  · have hopt : G.upperValue G.value s (fA s) = G.value s := by
      calc G.upperValue G.value s (fA s)
          = G.shapleyOperator G.value s := (hfA_mem s).2
        _ = G.value s := congrFun (congrArg DFunLike.coe G.value_fixed) s
    exact (G.mixedPayoff_le_upperValue G.value s (fA s) ν).trans_eq hopt
  · have hopt : G.lowerValue G.value s (fB s) = G.value s := by
      have hmax_eq : G.lowerValue G.value s (fB s) =
          ParametricOptimization.maximumValue (fun _ : S ↦ Set.univ)
            (fun p : S × ProbabilityMeasure B ↦ G.lowerValue G.value p.1 p.2) s :=
        (ParametricOptimization.mem_maximizers (fun _ : S ↦ Set.univ)
          (Function.uncurry fun s ν ↦ G.lowerValue G.value s ν)).mp (hfB_mem s) |>.2
      calc G.lowerValue G.value s (fB s)
          = G.shapleyOperator G.value s := by
              rw [G.shapleyOperator_eq_sup_inf G.value s]; exact hmax_eq
        _ = G.value s := congrFun (congrArg DFunLike.coe G.value_fixed) s
    change G.value s ≤
      ∫ b, (∫ a, G.jointModel.actionValue G.value s (a, b) ∂(μ : Measure A)) ∂(fB s : Measure B)
    rw [← G.mixedPayoff_eq_swap G.value s μ (fB s)]
    exact hopt.symm.trans_le (G.lowerValue_le_mixedPayoff G.value s μ (fB s))


end GeneralZeroSumGame

end OptimizationDynamics
