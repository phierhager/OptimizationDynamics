/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.ZeroSumGeneral
import Mathlib.MeasureTheory.Integral.Prod
import OptimizationDynamics.Meta.Provenance

/-!
# Value existence for general measurable-state zero-sum stochastic games (`17.19`)

Companion to `OptimizationDynamics.Game.Stochastic.ZeroSumGeneral`. Proves that for every initial
probability measure `μ₀ : Measure S` on an arbitrary measurable state space `S` and compact metric
Borel action spaces `A, B`, the measurable stationary Markov saddle kernels from
`exists_measurable_stationary_bellman_saddle` attain `∫ G.value dμ₀` and guarantee opposite bounds
against **every** full-history randomized behavioral opponent, yielding exact minimax value
existence (`[maitra1996]`, `[shapley1953]`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology Preorder
open scoped BoundedContinuousFunction ENNReal NNReal

namespace OptimizationDynamics.GeneralZeroSumGame

variable {S A B : Type*} [MeasurableSpace S]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty B]
  (G : GeneralZeroSumGame S A B) {μ₀ : Measure S}

/-- A measurable player strategy based on the complete past joint-action history and current
state, taking actions in `C`. -/
structure HistoryStrategy (S A B C : Type*) [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] where
  /-- Initial randomized action kernel given `s₀`. -/
  initial : Kernel S C
  /-- Continuation randomized action kernel given the past history and current state `s_{n+1}`. -/
  continuation : (n : ℕ) → Kernel (ControlledMarkovProcess.StateActionHistory
    (S := S) (A := A × B) n × S) C
  /-- Initial kernel is a Markov kernel. -/
  isMarkovKernel_initial : IsMarkovKernel initial := by infer_instance
  /-- Each continuation kernel is a Markov kernel. -/
  isMarkovKernel_continuation : ∀ n, IsMarkovKernel (continuation n) := by infer_instance

attribute [instance] HistoryStrategy.isMarkovKernel_initial
attribute [instance] HistoryStrategy.isMarkovKernel_continuation

/-- Embed a stationary Markov kernel `κ : Kernel S C` as a full-history strategy. -/
noncomputable def stationaryHistoryStrategy {C : Type*} [MeasurableSpace C]
    (κ : Kernel S C) [IsMarkovKernel κ] : HistoryStrategy S A B C where
  initial := κ
  continuation _ := κ.comap Prod.snd measurable_snd

/-- Combine two independent full-history strategies into a joint-action `StateActionPolicy`. -/
noncomputable def jointHistoryPolicy (σ : HistoryStrategy S A B A)
    (τ : HistoryStrategy S A B B) :
    ControlledMarkovProcess.StateActionPolicy (S := S) (A := A × B) where
  initial := σ.initial.prod τ.initial
  continuation n := (σ.continuation n).prod (τ.continuation n)

instance (σ : HistoryStrategy S A B A) (τ : HistoryStrategy S A B B) :
    IsMarkovKernel (jointHistoryPolicy σ τ).initial := by
  unfold jointHistoryPolicy; infer_instance

instance (σ : HistoryStrategy S A B A) (τ : HistoryStrategy S A B B) (n : ℕ) :
    IsMarkovKernel ((jointHistoryPolicy σ τ).continuation n) := by
  unfold jointHistoryPolicy; infer_instance

/-- Expected discounted cost under the Ionescu–Tulcea trajectory measure induced by `(σ, τ)`. -/
noncomputable def historyValue (σ : HistoryStrategy S A B A) (τ : HistoryStrategy S A B B)
    (μ₀ : Measure S) : ℝ :=
  G.jointModel.discountedReturn (jointHistoryPolicy σ τ) μ₀

/-- For a joint-action policy `π` and bounded measurable value `v`, relate the one-step Bellman
sum to the stage-`n` marginal integral of `actionValue v` and `v`. -/
private lemma history_stage_sum_eq [IsProbabilityMeasure μ₀]
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A × B))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (v : BoundedMeasurable S) (n : ℕ) :
    G.jointModel.stageCost π μ₀ n +
      G.jointModel.discount *
        ∫ ω, v (ω (n + 1)).1 ∂G.jointModel.stateActionTrajectoryMeasure π μ₀ =
      ∫ p : S × (A × B), G.jointModel.actionValue v p.1 p.2 ∂G.jointModel.jointMarginal π μ₀ n := by
  let M := G.jointModel
  have hm_int : Measurable (fun p : S × (A × B) ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × (A × B)))).integral_kernel_prod_right'
        (κ := M.transition)).measurable
  have hq_meas : Measurable (Function.uncurry fun s ab ↦ M.actionValue v s ab) :=
    M.measurable_cost.add (hm_int.const_mul _)
  have hq_int : Integrable (fun ω : ℕ → S × (A × B) ↦ ∫ s', v s' ∂M.transition (ω n))
      (M.stateActionTrajectoryMeasure π μ₀) :=
    Integrable.of_bound (hm_int.comp (measurable_pi_apply n)).aestronglyMeasurable ‖v‖
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using v.abs_integral_le_norm (M.transition (ω n)))
  rw [M.integral_nextState_trajectoryMeasure π μ₀ v n, ← integral_const_mul]
  dsimp only [GeneralMDP.stageCost]
  rw [← integral_add (M.integrable_stageCost π μ₀ n) (hq_int.const_mul _)]
  unfold GeneralMDP.jointMarginal
  exact (integral_map (φ := fun ω : ℕ → S × (A × B) ↦ ω n)
    (f := Function.uncurry fun s ab ↦ M.actionValue v s ab)
    (measurable_pi_apply n).aemeasurable hq_meas.aestronglyMeasurable).symm

/-- Disintegrate the stage-`m + 1` joint marginal into history, next state, and continuation
policy action law. -/
private lemma history_succ_laws [IsProbabilityMeasure μ₀]
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A × B))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)] (m : ℕ) :
    let M := G.jointModel
    let ρ := (M.stateActionTrajectoryMeasure π μ₀).map (frestrictLe m)
    let kS := M.transition.comap (fun h : ControlledMarkovProcess.StateActionHistory
        (S := S) (A := A × B) m ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))
    let μ_hs := ρ ⊗ₘ kS
    M.stateMarginal π μ₀ (m + 1) = μ_hs.map Prod.snd ∧
    M.jointMarginal π μ₀ (m + 1) =
      (μ_hs ⊗ₘ π.continuation m).map (fun x ↦ (x.1.2, x.2)) := by
  let M := G.jointModel
  let ρ := (M.stateActionTrajectoryMeasure π μ₀).map (frestrictLe m)
  let kS := M.transition.comap (fun h : ControlledMarkovProcess.StateActionHistory
      (S := S) (A := A × B) m ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))
  let μ_hs := ρ ⊗ₘ kS
  constructor
  · rw [M.stateMarginal_succ]; ext E hE
    have hcomp : M.jointMarginal π μ₀ m = ρ.map (fun h ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩) := by
      unfold GeneralMDP.jointMarginal
      dsimp only [ρ]
      exact (Measure.map_map (μ := M.stateActionTrajectoryMeasure π μ₀)
        (g := fun h : Finset.Iic m → S × (A × B) ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
        (f := frestrictLe m)
        (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))
        (measurable_frestrictLe m)).symm
    rw [hcomp, Measure.bind_apply hE (Kernel.aemeasurable _), Measure.map_apply measurable_snd hE,
      Measure.compProd_apply (measurable_snd hE),
      lintegral_map (M.transition.measurable_coe hE)
        (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))]
    rfl
  · rw [M.jointMarginal_succ]; ext E hE
    have hf : Measurable (fun x : (ControlledMarkovProcess.StateActionHistory
        (S := S) (A := A × B) m × S) × (A × B) ↦ (x.1.2, x.2)) := by fun_prop
    rw [Measure.bind_apply hE (Kernel.aemeasurable _), Measure.map_apply hf hE,
      Measure.compProd_apply (hf hE),
      Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hf hE))]
    refine lintegral_congr fun h ↦ ?_
    rw [ControlledMarkovProcess.stateActionTransition, Kernel.compProd_apply hE,
      ControlledMarkovProcess.stateActionStateTransition_apply]
    rfl

/-- Telescoping bound converting a one-step Bellman inequality into a discounted-return bound. -/
private lemma history_rem_tendsto_zero [IsProbabilityMeasure μ₀]
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A × B))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (v : BoundedMeasurable S) :
    Tendsto (fun N : ℕ ↦ (G.jointModel.discount : ℝ) ^ N *
      ∫ ω, v (ω N).1 ∂G.jointModel.stateActionTrajectoryMeasure π μ₀) atTop (𝓝 0) := by
  let M := G.jointModel
  refine squeeze_zero_norm (fun N ↦ ?_)
    (by simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
        M.discount_lt_one_real).mul_const ‖v‖)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg N)]
  have hbd : |∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀| ≤ ‖v‖ := by
    calc |∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀|
        = |∫ s, v s ∂M.stateMarginal π μ₀ N| := by
          unfold GeneralMDP.stateMarginal
          rw [integral_map (φ := fun ω : ℕ → S × (A × B) ↦ (ω N).1)
            (measurable_fst.comp (measurable_pi_apply N)).aemeasurable
            v.stronglyMeasurable.aestronglyMeasurable]
      _ ≤ ‖v‖ := v.abs_integral_le_norm _
  exact mul_le_mul_of_nonneg_left hbd (pow_nonneg M.discount_nonneg N)

/-- Telescoping Bellman upper guarantee for a stationary minimizing Markov kernel against any
full-history randomized behavioral maximizing opponent. -/
private lemma historyValue_stationary_min_le [IsProbabilityMeasure μ₀]
    (κA : Kernel S A) [IsMarkovKernel κA]
    (hmin : ∀ s (ν : ProbabilityMeasure B),
      ∫ a, (∫ b, G.jointModel.actionValue G.value s (a, b) ∂(ν : Measure B)) ∂κA s ≤ G.value s)
    (τ : HistoryStrategy S A B B) :
    G.historyValue (stationaryHistoryStrategy κA) τ μ₀ ≤ ∫ s, G.value s ∂μ₀ := by
  let π := jointHistoryPolicy (stationaryHistoryStrategy κA) τ
  let M := G.jointModel
  let v := G.value
  have hm_int : Measurable (fun p : S × (A × B) ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × (A × B)))).integral_kernel_prod_right'
        (κ := M.transition)).measurable
  have hq_meas : Measurable (Function.uncurry fun s ab ↦ M.actionValue v s ab) :=
    M.measurable_cost.add (hm_int.const_mul _)
  have hstep (n : ℕ) :
      M.stageCost π μ₀ n +
          M.discount * ∫ ω, v (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ₀ ≤
        ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ := by
    have hQ_int : Integrable (Function.uncurry fun s ab ↦ M.actionValue v s ab)
        (M.jointMarginal π μ₀ n) :=
      Integrable.of_bound hq_meas.aestronglyMeasurable (M.costBound + M.discount * ‖v‖)
        (Eventually.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs, Function.uncurry] using M.abs_actionValue_le v p.1 p.2)
    have hmap_v : ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ s, v s ∂M.stateMarginal π μ₀ n := by
      unfold GeneralMDP.stateMarginal
      exact (integral_map (φ := fun ω : ℕ → S × (A × B) ↦ (ω n).1)
        (measurable_fst.comp (measurable_pi_apply n)).aemeasurable
        v.stronglyMeasurable.aestronglyMeasurable).symm
    rw [G.history_stage_sum_eq π v n, hmap_v]
    cases n with
    | zero =>
      rw [M.jointMarginal_zero, M.stateMarginal_zero,
        ControlledMarkovProcess.initialStateActionLaw]
      have hQ0 : Integrable (fun p : S × (A × B) ↦ M.actionValue v p.1 p.2) (μ₀ ⊗ₘ π.initial) := by
        rwa [M.jointMarginal_zero, ControlledMarkovProcess.initialStateActionLaw] at hQ_int
      rw [Measure.integral_compProd hQ0]
      refine integral_mono hQ0.integral_compProd (v.integrable μ₀) fun s ↦ ?_
      rw [show π.initial s = (κA s).prod (τ.initial s) from Kernel.prod_apply _ _ _]
      dsimp only [Prod.fst, Prod.snd]
      rw [integral_prod (fun ab : A × B ↦ M.actionValue v s ab)
        ((G.stagePayoffCont v s).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      exact hmin s ⟨τ.initial s, inferInstance⟩
    | succ m =>
      obtain ⟨hs_eq, hj_eq⟩ := G.history_succ_laws (μ₀ := μ₀) π m
      let μ_hs := (M.stateActionTrajectoryMeasure π μ₀).map (frestrictLe m) ⊗ₘ
        M.transition.comap (fun h : ControlledMarkovProcess.StateActionHistory
          (S := S) (A := A × B) m ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
          (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))
      have hQ_cp : Integrable (fun x : ((ControlledMarkovProcess.StateActionHistory
            (S := S) (A := A × B) m) × S) × (A × B) ↦
            M.actionValue v x.1.2 x.2) (μ_hs ⊗ₘ π.continuation m) := by
        have hm' : Measurable (fun x : ((ControlledMarkovProcess.StateActionHistory
            (S := S) (A := A × B) m) × S) × (A × B) ↦ (x.1.2, x.2)) := by fun_prop
        exact (integrable_map_measure hq_meas.aestronglyMeasurable hm'.aemeasurable).mp
          (by rwa [← hj_eq])
      have hf : Measurable (fun x : (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := A × B) m × S) × (A × B) ↦ (x.1.2, x.2)) := by fun_prop
      rw [hj_eq, hs_eq,
        integral_map (f := fun p : S × (A × B) ↦ G.jointModel.actionValue v p.1 p.2)
          hf.aemeasurable hq_meas.aestronglyMeasurable,
        integral_map measurable_snd.aemeasurable v.stronglyMeasurable.aestronglyMeasurable,
        Measure.integral_compProd hQ_cp]
      refine integral_mono hQ_cp.integral_compProd
        (Integrable.of_bound (v.measurable.comp measurable_snd).aestronglyMeasurable ‖v‖
          (Eventually.of_forall fun hs ↦ by
            simpa only [Real.norm_eq_abs] using v.abs_apply_le_norm _))
        fun ⟨h, s⟩ ↦ ?_
      rw [show π.continuation m (h, s) = (κA s).prod (τ.continuation m (h, s)) from
        Kernel.prod_apply _ _ _]
      dsimp only [Prod.fst, Prod.snd]
      rw [integral_prod (fun ab : A × B ↦ M.actionValue v s ab)
        ((G.stagePayoffCont v s).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      exact hmin s ⟨τ.continuation m (h, s), inferInstance⟩
  have htele (N : ℕ) :
      ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * M.stageCost π μ₀ n ≤
        ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ -
          (M.discount : ℝ) ^ N * ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀ := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hn := mul_le_mul_of_nonneg_left (hstep N) (pow_nonneg M.discount_nonneg N)
      rw [Finset.sum_range_succ, pow_succ]; linarith
  have h0 : ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ = ∫ s, v s ∂μ₀ := by
    conv_rhs => rw [← M.stateMarginal_zero π μ₀]
    unfold GeneralMDP.stateMarginal
    exact (integral_map (φ := fun ω : ℕ → S × (A × B) ↦ (ω 0).1)
      (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
      v.stronglyMeasurable.aestronglyMeasurable).symm
  refine le_of_tendsto_of_tendsto
    (M.summable_discounted_stageCost π μ₀).hasSum.tendsto_sum_nat
    (by simpa only [sub_zero] using
      tendsto_const_nhds.sub (G.history_rem_tendsto_zero (μ₀ := μ₀) π v))
    (Eventually.of_forall fun N ↦ by rw [← h0]; exact htele N)

/-- Telescoping Bellman lower guarantee for a stationary maximizing Markov kernel against any
full-history randomized behavioral minimizing opponent. -/
private lemma le_historyValue_stationary_max [IsProbabilityMeasure μ₀]
    (κB : Kernel S B) [IsMarkovKernel κB]
    (hmax : ∀ s (μ : ProbabilityMeasure A),
      G.value s ≤ ∫ b, (∫ a, G.jointModel.actionValue G.value s (a, b) ∂(μ : Measure A)) ∂κB s)
    (σ : HistoryStrategy S A B A) :
    ∫ s, G.value s ∂μ₀ ≤ G.historyValue σ (stationaryHistoryStrategy κB) μ₀ := by
  let π := jointHistoryPolicy σ (stationaryHistoryStrategy κB)
  let M := G.jointModel
  let v := G.value
  have hm_int : Measurable (fun p : S × (A × B) ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × (A × B)))).integral_kernel_prod_right'
        (κ := M.transition)).measurable
  have hq_meas : Measurable (Function.uncurry fun s ab ↦ M.actionValue v s ab) :=
    M.measurable_cost.add (hm_int.const_mul _)
  have hstep (n : ℕ) :
      ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ ≤
        M.stageCost π μ₀ n +
          M.discount * ∫ ω, v (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ₀ := by
    have hQ_int : Integrable (Function.uncurry fun s ab ↦ M.actionValue v s ab)
        (M.jointMarginal π μ₀ n) :=
      Integrable.of_bound hq_meas.aestronglyMeasurable (M.costBound + M.discount * ‖v‖)
        (Eventually.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs, Function.uncurry] using M.abs_actionValue_le v p.1 p.2)
    have hmap_v : ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ s, v s ∂M.stateMarginal π μ₀ n := by
      unfold GeneralMDP.stateMarginal
      exact (integral_map (φ := fun ω : ℕ → S × (A × B) ↦ (ω n).1)
        (measurable_fst.comp (measurable_pi_apply n)).aemeasurable
        v.stronglyMeasurable.aestronglyMeasurable).symm
    rw [G.history_stage_sum_eq π v n, hmap_v]
    cases n with
    | zero =>
      rw [M.jointMarginal_zero, M.stateMarginal_zero,
        ControlledMarkovProcess.initialStateActionLaw]
      have hQ0 : Integrable (fun p : S × (A × B) ↦ M.actionValue v p.1 p.2) (μ₀ ⊗ₘ π.initial) := by
        rwa [M.jointMarginal_zero, ControlledMarkovProcess.initialStateActionLaw] at hQ_int
      rw [Measure.integral_compProd hQ0]
      refine integral_mono (v.integrable μ₀) hQ0.integral_compProd fun s ↦ ?_
      rw [show π.initial s = (σ.initial s).prod (κB s) from Kernel.prod_apply _ _ _]
      dsimp only [Prod.fst, Prod.snd]
      rw [integral_prod_symm (fun ab : A × B ↦ M.actionValue v s ab)
        ((G.stagePayoffCont v s).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      exact hmax s ⟨σ.initial s, inferInstance⟩
    | succ m =>
      obtain ⟨hs_eq, hj_eq⟩ := G.history_succ_laws (μ₀ := μ₀) π m
      let μ_hs := (M.stateActionTrajectoryMeasure π μ₀).map (frestrictLe m) ⊗ₘ
        M.transition.comap (fun h : ControlledMarkovProcess.StateActionHistory
          (S := S) (A := A × B) m ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
          (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))
      have hQ_cp : Integrable (fun x : ((ControlledMarkovProcess.StateActionHistory
            (S := S) (A := A × B) m) × S) × (A × B) ↦
            M.actionValue v x.1.2 x.2) (μ_hs ⊗ₘ π.continuation m) := by
        have hm' : Measurable (fun x : ((ControlledMarkovProcess.StateActionHistory
            (S := S) (A := A × B) m) × S) × (A × B) ↦ (x.1.2, x.2)) := by fun_prop
        exact (integrable_map_measure hq_meas.aestronglyMeasurable hm'.aemeasurable).mp
          (by rwa [← hj_eq])
      have hf : Measurable (fun x : (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := A × B) m × S) × (A × B) ↦ (x.1.2, x.2)) := by fun_prop
      rw [hj_eq, hs_eq,
        integral_map (f := fun p : S × (A × B) ↦ G.jointModel.actionValue v p.1 p.2)
          hf.aemeasurable hq_meas.aestronglyMeasurable,
        integral_map measurable_snd.aemeasurable v.stronglyMeasurable.aestronglyMeasurable,
        Measure.integral_compProd hQ_cp]
      refine integral_mono
        (Integrable.of_bound (v.measurable.comp measurable_snd).aestronglyMeasurable ‖v‖
          (Eventually.of_forall fun hs ↦ by
            simpa only [Real.norm_eq_abs] using v.abs_apply_le_norm _))
        hQ_cp.integral_compProd fun ⟨h, s⟩ ↦ ?_
      rw [show π.continuation m (h, s) = (σ.continuation m (h, s)).prod (κB s) from
        Kernel.prod_apply _ _ _]
      dsimp only [Prod.fst, Prod.snd]
      rw [integral_prod_symm (fun ab : A × B ↦ M.actionValue v s ab)
        ((G.stagePayoffCont v s).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      exact hmax s ⟨σ.continuation m (h, s), inferInstance⟩
  have htele (N : ℕ) :
      ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ -
          (M.discount : ℝ) ^ N * ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀ ≤
        ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * M.stageCost π μ₀ n := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hn := mul_le_mul_of_nonneg_left (hstep N) (pow_nonneg M.discount_nonneg N)
      rw [Finset.sum_range_succ, pow_succ]; linarith
  have h0 : ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ = ∫ s, v s ∂μ₀ := by
    conv_rhs => rw [← M.stateMarginal_zero π μ₀]
    unfold GeneralMDP.stateMarginal
    exact (integral_map (φ := fun ω : ℕ → S × (A × B) ↦ (ω 0).1)
      (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
      v.stronglyMeasurable.aestronglyMeasurable).symm
  refine le_of_tendsto_of_tendsto
    (by simpa only [sub_zero] using
      tendsto_const_nhds.sub (G.history_rem_tendsto_zero (μ₀ := μ₀) π v))
    (M.summable_discounted_stageCost π μ₀).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ by rw [← h0]; exact htele N)

/-- **Measurable stationary saddle strategies against all full-history behavioral opponents
(`17.19`, [maitra1996], [shapley1953]).** There exist Borel-measurable Markov kernels
`κA : Kernel S A` and `κB : Kernel S B` such that for every initial probability measure
`μ₀ : Measure S`, `(κA, κB)` attains `∫ G.value dμ₀` and guarantees opposite bounds against every
full-history randomized behavioral opponent. This differs from [shapley1953] by holding over
arbitrary measurable state spaces and compact metric Borel action spaces. -/
@[main_result,
  cite maitra1996 "Theorem 4.3.2, optimal stationary strategies against history policies"
  (relation := adapted)]
theorem exists_measurable_stationary_saddle_against_history :
    ∃ (κA : Kernel S A) (κB : Kernel S B) (_ : IsMarkovKernel κA) (_ : IsMarkovKernel κB),
      ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
        G.historyValue (stationaryHistoryStrategy κA) (stationaryHistoryStrategy κB) μ₀ =
          ∫ s, G.value s ∂μ₀ ∧
        (∀ τ : HistoryStrategy S A B B,
          G.historyValue (stationaryHistoryStrategy κA) τ μ₀ ≤ ∫ s, G.value s ∂μ₀) ∧
        (∀ σ : HistoryStrategy S A B A,
          ∫ s, G.value s ∂μ₀ ≤ G.historyValue σ (stationaryHistoryStrategy κB) μ₀) := by
  obtain ⟨κA, κB, hκA, hκB, hsad⟩ := G.exists_measurable_stationary_bellman_saddle
  have := hκA; have := hκB
  refine ⟨κA, κB, hκA, hκB, fun μ₀ _ ↦ ?_⟩
  have hle := fun τ ↦ G.historyValue_stationary_min_le (μ₀ := μ₀) κA (fun s ν ↦ (hsad s).1 ν) τ
  have hge := fun σ ↦ G.le_historyValue_stationary_max (μ₀ := μ₀) κB (fun s μ ↦ (hsad s).2 μ) σ
  exact ⟨le_antisymm (hle (stationaryHistoryStrategy κB)) (hge (stationaryHistoryStrategy κA)),
    hle, hge⟩

/-- **Zero-sum stochastic game value existence (`17.19`, [maitra1996], [shapley1953]).** On an
arbitrary measurable state space `S` and compact metric Borel action spaces `A, B`, for every
initial probability measure `μ₀ : Measure S`, the upper and lower values over all full-history
randomized behavioral strategies coincide and equal `∫ s, G.value s ∂μ₀`. This differs from
[shapley1953] by proving exact minimax value existence on general measurable state spaces and
compact metric action spaces. -/
@[main_result, cite maitra1996 "Theorem 4.3.2, value existence for zero-sum stochastic games"
  (relation := adapted)]
theorem zeroSum_stochastic_game_value_exists (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    (⨅ σ : HistoryStrategy S A B A, ⨆ τ : HistoryStrategy S A B B, G.historyValue σ τ μ₀) =
      ∫ s, G.value s ∂μ₀ ∧
    (⨆ τ : HistoryStrategy S A B B, ⨅ σ : HistoryStrategy S A B A, G.historyValue σ τ μ₀) =
      ∫ s, G.value s ∂μ₀ := by
  obtain ⟨κA, κB, hκA, hκB, h⟩ := G.exists_measurable_stationary_saddle_against_history
  have := hκA; have := hκB
  obtain ⟨_, hle, hge⟩ := h μ₀
  let σ₀ : HistoryStrategy S A B A := stationaryHistoryStrategy κA
  let τ₀ : HistoryStrategy S A B B := stationaryHistoryStrategy κB
  have : Nonempty (HistoryStrategy S A B A) := ⟨σ₀⟩
  have : Nonempty (HistoryStrategy S A B B) := ⟨τ₀⟩
  have hbdd_hi : ∀ σ : HistoryStrategy S A B A,
      BddAbove (range fun τ : HistoryStrategy S A B B ↦ G.historyValue σ τ μ₀) := fun σ ↦ by
    refine ⟨G.jointModel.costBound / (1 - G.jointModel.discount), ?_⟩
    rintro _ ⟨τ, rfl⟩
    have h1 := G.jointModel.abs_discountedReturn_le (jointHistoryPolicy σ τ) μ₀
    exact (abs_le.mp h1).2
  have hbdd_lo : ∀ τ : HistoryStrategy S A B B,
      BddBelow (range fun σ : HistoryStrategy S A B A ↦ G.historyValue σ τ μ₀) := fun τ ↦ by
    refine ⟨-(G.jointModel.costBound / (1 - G.jointModel.discount)), ?_⟩
    rintro _ ⟨σ, rfl⟩
    have h1 := G.jointModel.abs_discountedReturn_le (jointHistoryPolicy σ τ) μ₀
    exact (abs_le.mp h1).1
  have hmin_le_max :
      (⨆ τ' : HistoryStrategy S A B B, ⨅ σ' : HistoryStrategy S A B A, G.historyValue σ' τ' μ₀) ≤
      (⨅ σ' : HistoryStrategy S A B A,
        ⨆ τ' : HistoryStrategy S A B B, G.historyValue σ' τ' μ₀) := by
    refine ciSup_le fun τ' ↦ le_ciInf fun σ' ↦ ?_
    exact (ciInf_le (hbdd_lo τ') σ').trans (le_ciSup (hbdd_hi σ') τ')
  have hup_le : (⨅ σ, ⨆ τ, G.historyValue σ τ μ₀) ≤ ∫ s, G.value s ∂μ₀ :=
    (ciInf_le ⟨-(G.jointModel.costBound / (1 - G.jointModel.discount)), by
      rintro _ ⟨σ, rfl⟩
      have h1 := G.jointModel.abs_discountedReturn_le (jointHistoryPolicy σ τ₀) μ₀
      exact (abs_le.mp h1).1.trans (le_ciSup (hbdd_hi σ) τ₀)⟩ σ₀).trans (ciSup_le hle)
  have hlo_ge : ∫ s, G.value s ∂μ₀ ≤ (⨆ τ, ⨅ σ, G.historyValue σ τ μ₀) :=
    (le_ciInf hge).trans (le_ciSup ⟨G.jointModel.costBound / (1 - G.jointModel.discount), by
      rintro _ ⟨τ, rfl⟩
      have h1 := G.jointModel.abs_discountedReturn_le (jointHistoryPolicy σ₀ τ) μ₀
      exact (ciInf_le (hbdd_lo τ) σ₀).trans (abs_le.mp h1).2⟩ τ₀)
  exact ⟨le_antisymm hup_le (hlo_ge.trans hmin_le_max),
    le_antisymm (hmin_le_max.trans hup_le) hlo_ge⟩

end OptimizationDynamics.GeneralZeroSumGame
