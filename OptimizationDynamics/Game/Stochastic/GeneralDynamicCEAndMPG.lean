/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Measure.Prokhorov
public import OptimizationDynamics.Game.Stochastic.GeneralPoliciesAndCorrelated
public import OptimizationDynamics.Game.Stochastic.GeneralActionValueAndGap

/-! # Dynamic CE, Markov CCE, and general Markov potential games (`17.23`, `17.24`, `17.27`)

Builds directly on `GeneralMarkovGame`, `GeneralPoliciesAndCorrelated`, and
`GeneralActionValueAndGap` (arbitrary measurable state space `S`, finite player set `ι`,
state-dependent compact metric Borel admissible action spaces `A i`, and player-specific discounts
`discount i < 1`) to formalize:

## Main results
- **`17.23` (Dynamic correlated equilibria):**
  - `dynamic_ce_bellman_obedience_and_bound`: every admissible `IsMarkovCorrelatedEquilibrium γ`
    yields a Bellman subsolution against every measurable recommendation-contingent stationary
    deviation rule `δ : S → A i → A i` and satisfies `|V_i^γ(s)| ≤ C_i / (1 - γ_i)`.
  - `dynamic_ce_mixture_and_mpe_embedding`: convexity of `OneStageCE v s` under `probMix`, finite
    convex mixtures via `Finset`, and embedding of every admissible MPE into dynamic CE/CCE with
    identical values and returns.
- **`17.24` (Markov coarse correlated equilibria):**
  - `markov_cce_blocks_multistage_deviations`: for any admissible
    `IsMarkovCoarseCorrelatedEquilibrium γ` and any admissible unconditional stationary deviation
    kernel `σ : Kernel S (A i)`, `G.correlatedStationaryValue γ i` is a Bellman subsolution for
    the deviated evaluation operator `T_i^{γ, σ}` and hence lies below the unique infinite-horizon
    deviated value function at every state and every initial probability measure `μ₀`.
  - `markov_cce_one_stage_convex_compact`: convexity, weak compactness, and inclusion
    `OneStageCE v s ⊆ OneStageCCE v s` for the one-stage coarse-correlated equilibrium polytope.
- **`17.27` (Markov potential games on general `GeneralMarkovGame`):**
  - `general_mpg_nash_gap_eq_potential_drop`: exact unilateral deviation identity and upgrade of
    any admissible global minimizer of a Markov potential `Φ` to a full-history policy-space Nash
    equilibrium `IsFullHistoryPolicySpaceNash μ₀ κ`.
  - `general_mpg_potential_nash_gap_bound`: explicit `playerNashGap ≤ Φ κ - Φ_min`, total
    `nashGap ≤ |ι| * (Φ κ - Φ_min)`, and finite improvement path length bound
    `T ≤ (Φ κ₀ - Φ_min) / ε`.
  - `general_mpg_of_common_cost_and_team_opt`: every identical-interest team Markov game on
    arbitrary measurable `S` and compact metric Borel action spaces `A i` is a general and uniform
    Markov potential game, and any `μ₀`-a.e. minimizer of a uniform potential is a full-history
    policy-space Nash equilibrium.

Note: Reuses existing verified repository BibTeX keys `[aumann1974]`, `[monderer1996]`, and
`[leonardos2022]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMarkovGame

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace S]
  [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
  (G : GeneralMarkovGame ι S A)

/-! ### Part 1: Dynamic correlated equilibria (`17.23`) -/

section DynamicCE

/-- Deviated Bellman evaluation operator for player `i` applying a measurable recommendation-
contingent deviation rule `δ : S → A i → A i` to recommendations drawn from `γ`. -/
noncomputable def correlatedDevEvalOp (γ : CorrelatedStationaryPolicy ι S A) (i : ι)
    (δ : S → A i → A i) (hδ : Measurable (Function.uncurry δ))
    (v : BoundedMeasurable S) : BoundedMeasurable S where
  toFun s := ∫ a, (G.playerMDP i).actionValue v s (Function.update a i (δ s (a i))) ∂γ.kernel s
  measurable_toFun := by
    have hm_int : Measurable (fun p : S × (∀ j, A j) ↦ ∫ s', v s' ∂G.transition p) :=
      ((v.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × (∀ j, A j)))).integral_kernel_prod_right'
          (κ := G.transition)).measurable
    have hq_meas : Measurable (Function.uncurry fun s a ↦ (G.playerMDP i).actionValue v s a) :=
      (G.measurable_cost i).add (hm_int.const_mul _)
    have hm_arg : Measurable (fun p : S × (∀ j, A j) ↦
        (p.1, Function.update p.2 i (δ p.1 (p.2 i)))) :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun j ↦ by
        by_cases h : j = i
        · subst h; simp only [Function.update_self]
          exact hδ.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
        · simp only [Function.update_of_ne h]
          exact (measurable_pi_apply j).comp measurable_snd)
    exact ((hq_meas.comp hm_arg).stronglyMeasurable.integral_kernel_prod_right'
      (κ := γ.kernel)).measurable
  exists_bound := by
    refine ⟨(G.playerMDP i).costBound + (G.discount i : ℝ) * ‖v‖, fun s ↦ ?_⟩
    have hq_meas : Measurable (fun a : ∀ j, A j ↦
        (G.playerMDP i).actionValue v s (Function.update a i (δ s (a i)))) :=
      (G.stagePayoffCont i v s).continuous.measurable.comp (measurable_pi_iff.mpr fun j ↦ by
        by_cases h : j = i
        · subst h; simp only [Function.update_self]
          exact (hδ.comp (measurable_const.prodMk measurable_id)).comp (measurable_pi_apply j)
        · simp only [Function.update_of_ne h]; exact measurable_pi_apply j)
    have hq_int : Integrable (fun a : ∀ j, A j ↦
        (G.playerMDP i).actionValue v s (Function.update a i (δ s (a i)))) (γ.kernel s) :=
      Integrable.of_bound hq_meas.aestronglyMeasurable
        ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖v‖)
        (ae_of_all _ fun a ↦ Real.norm_eq_abs _ ▸ (G.playerMDP i).abs_actionValue_le v s _)
    calc |∫ a, (G.playerMDP i).actionValue v s (Function.update a i (δ s (a i))) ∂γ.kernel s|
        = ‖∫ a, (G.playerMDP i).actionValue v s (Function.update a i (δ s (a i))) ∂γ.kernel s‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ a, ‖(G.playerMDP i).actionValue v s (Function.update a i (δ s (a i)))‖ ∂γ.kernel s :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖v‖) ∂γ.kernel s :=
          integral_mono hq_int.norm (integrable_const _) fun a ↦
            Real.norm_eq_abs _ ▸ (G.playerMDP i).abs_actionValue_le v s _
      _ = (G.playerMDP i).costBound + (G.discount i : ℝ) * ‖v‖ := by simp

/-- Strict `(G.discount i)`-contraction of `correlatedDevEvalOp`. -/
theorem correlated_dev_eval_op_contracting (γ : CorrelatedStationaryPolicy ι S A) (i : ι)
    (δ : S → A i → A i) (hδ : Measurable (Function.uncurry δ)) :
    ContractingWith (G.discount i) (G.correlatedDevEvalOp γ i δ hδ) := by
  refine ⟨G.discount_lt_one i, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm (a := v) (b := w),
    BoundedMeasurable.dist_le_iff (mul_nonneg (G.discount i).coe_nonneg (norm_nonneg (v - w)))]
  intro s
  have hm_d : Measurable (fun a : ∀ j, A j ↦ Function.update a i (δ s (a i))) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases h : j = i
      · subst h; simp only [Function.update_self]
        exact (hδ.comp (measurable_const.prodMk measurable_id)).comp (measurable_pi_apply j)
      · simp only [Function.update_of_ne h]; exact measurable_pi_apply j
  have hv_int : Integrable (fun a ↦ (G.playerMDP i).actionValue v s
      (Function.update a i (δ s (a i)))) (γ.kernel s) :=
    Integrable.of_bound
      ((G.stagePayoffCont i v s).continuous.measurable.comp hm_d).aestronglyMeasurable
      ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖v‖)
      (ae_of_all _ fun a ↦ Real.norm_eq_abs _ ▸ (G.playerMDP i).abs_actionValue_le v s _)
  have hw_int : Integrable (fun a ↦ (G.playerMDP i).actionValue w s
      (Function.update a i (δ s (a i)))) (γ.kernel s) :=
    Integrable.of_bound
      ((G.stagePayoffCont i w s).continuous.measurable.comp hm_d).aestronglyMeasurable
      ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖w‖)
      (ae_of_all _ fun a ↦ Real.norm_eq_abs _ ▸ (G.playerMDP i).abs_actionValue_le w s _)
  calc |(G.correlatedDevEvalOp γ i δ hδ v) s - (G.correlatedDevEvalOp γ i δ hδ w) s|
      = |∫ a, ((G.playerMDP i).actionValue v s (Function.update a i (δ s (a i))) -
          (G.playerMDP i).actionValue w s (Function.update a i (δ s (a i)))) ∂γ.kernel s| := by
        change |(∫ a, _ ∂γ.kernel s) - (∫ a, _ ∂γ.kernel s)| = _
        rw [← integral_sub hv_int hw_int]
    _ = ‖∫ a, ((G.playerMDP i).actionValue v s (Function.update a i (δ s (a i))) -
          (G.playerMDP i).actionValue w s (Function.update a i (δ s (a i)))) ∂γ.kernel s‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ a, ‖(G.playerMDP i).actionValue v s (Function.update a i (δ s (a i))) -
          (G.playerMDP i).actionValue w s (Function.update a i (δ s (a i)))‖ ∂γ.kernel s :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _, ((G.discount i : ℝ) * ‖v - w‖) ∂γ.kernel s :=
        integral_mono (hv_int.sub hw_int).norm (integrable_const _) fun a ↦ by
          rw [Real.norm_eq_abs]
          exact (G.playerMDP i).abs_actionValue_sub_le v w s _
    _ = (G.discount i : ℝ) * ‖v - w‖ := by simp

/-- Monotonicity of `correlatedDevEvalOp` in continuation value `v`. -/
private theorem correlatedDevEvalOp_mono (γ : CorrelatedStationaryPolicy ι S A) (i : ι)
    (δ : S → A i → A i) (hδ : Measurable (Function.uncurry δ))
    {v w : BoundedMeasurable S} (hvw : ∀ s, v s ≤ w s) :
    ∀ s, G.correlatedDevEvalOp γ i δ hδ v s ≤ G.correlatedDevEvalOp γ i δ hδ w s := by
  intro s
  have hm_d : Measurable (fun a : ∀ j, A j ↦ Function.update a i (δ s (a i))) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases h : j = i
      · subst h; simp only [Function.update_self]
        exact (hδ.comp (measurable_const.prodMk measurable_id)).comp (measurable_pi_apply j)
      · simp only [Function.update_of_ne h]; exact measurable_pi_apply j
  have hv_int : Integrable (fun a ↦ (G.playerMDP i).actionValue v s
      (Function.update a i (δ s (a i)))) (γ.kernel s) :=
    Integrable.of_bound
      ((G.stagePayoffCont i v s).continuous.measurable.comp hm_d).aestronglyMeasurable
      ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖v‖)
      (ae_of_all _ fun a ↦ Real.norm_eq_abs _ ▸ (G.playerMDP i).abs_actionValue_le v s _)
  have hw_int : Integrable (fun a ↦ (G.playerMDP i).actionValue w s
      (Function.update a i (δ s (a i)))) (γ.kernel s) :=
    Integrable.of_bound
      ((G.stagePayoffCont i w s).continuous.measurable.comp hm_d).aestronglyMeasurable
      ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖w‖)
      (ae_of_all _ fun a ↦ Real.norm_eq_abs _ ▸ (G.playerMDP i).abs_actionValue_le w s _)
  refine integral_mono hv_int hw_int fun a ↦ ?_
  change G.cost i s _ + (G.discount i : ℝ) * ∫ s', v s' ∂G.transition _ ≤
    G.cost i s _ + (G.discount i : ℝ) * ∫ s', w s' ∂G.transition _
  refine add_le_add_right (mul_le_mul_of_nonneg_left
    (integral_mono (v.integrable _) (w.integrable _) hvw) (G.discount i).coe_nonneg) _

/-- **Dynamic correlated equilibrium multi-stage obedience and value bound (`17.23`,
[aumann1974]).**
Let `γ : CorrelatedStationaryPolicy ι S A` satisfy `G.IsMarkovCorrelatedEquilibrium γ`. Then:
1. **Multi-stage obedience:** For every player `i` and every jointly measurable admissible
   recommendation-contingent deviation rule `δ : S → A i → A i`, player `i`'s correlated value
   `v_i = G.correlatedStationaryValue γ i` is a Bellman subsolution
   (`v_i s ≤ G.correlatedDevEvalOp γ i δ hδ v_i s`) and therefore lies below the unique
   infinite-horizon deviated fixed-point value `v_i^{γ, δ}` at every state `s` and every initial
   probability measure `μ₀`.
2. **Uniform value bound:** For every player `i` and state `s`,
   `|G.correlatedStationaryValue γ i s| ≤ (G.playerMDP i).costBound / (1 - G.discount i)`.
Adapted from [aumann1974] (differs from static correlated equilibrium by proving infinite-horizon
multi-stage obedience via contraction monotonicity on arbitrary measurable state spaces and compact
metric Borel action spaces). -/
@[main_result, cite aumann1974 "Section 2, dynamic correlated equilibrium multi-stage obedience"
  (relation := adapted)]
theorem dynamic_ce_bellman_obedience_and_bound
    (γ : CorrelatedStationaryPolicy ι S A) (hce : G.IsMarkovCorrelatedEquilibrium γ) :
    (∀ (i : ι) (δ : S → A i → A i) (hδ : Measurable (Function.uncurry δ)),
      (∀ s ai, δ s ai ∈ G.admissible i s) →
      let vi := G.correlatedStationaryValue γ i
      let vdev := (G.correlated_dev_eval_op_contracting γ i δ hδ).fixedPoint
        (G.correlatedDevEvalOp γ i δ hδ)
      (∀ s, vi s ≤ G.correlatedDevEvalOp γ i δ hδ vi s) ∧
      (∀ s, vi s ≤ vdev s) ∧
      (∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀], ∫ s, vi s ∂μ₀ ≤ ∫ s, vdev s ∂μ₀)) ∧
    (∀ (i : ι) (s : S),
      |G.correlatedStationaryValue γ i s| ≤
        (G.playerMDP i).costBound / (1 - (G.discount i : ℝ))) := by
  refine ⟨fun i δ hδ hadm ↦ ?_, fun i s ↦ ?_⟩
  · intro vi vdev
    have hsub : ∀ s, vi s ≤ G.correlatedDevEvalOp γ i δ hδ vi s := fun s ↦ by
      have hfix : G.correlatedPlayerEvalOperator γ i vi s = vi s :=
        congrFun (congrArg DFunLike.coe (G.correlatedStationaryValue_fixed γ i)) s
      rw [← hfix]
      exact hce.2 i s (δ s) (hδ.comp (measurable_const.prodMk measurable_id)) (hadm s)
    have hiter : ∀ n s, vi s ≤ ((G.correlatedDevEvalOp γ i δ hδ)^[n] vi) s := fun n ↦ by
      induction n with
      | zero => intro s; exact le_rfl
      | succ n ih =>
        intro s
        rw [Function.iterate_succ_apply']
        exact (hsub s).trans (G.correlatedDevEvalOp_mono γ i δ hδ ih s)
    have hle : ∀ s, vi s ≤ vdev s := fun s ↦ by
      have htend := (G.correlated_dev_eval_op_contracting γ i δ hδ).tendsto_iterate_fixedPoint vi
      have hpt : Tendsto (fun n ↦ ((G.correlatedDevEvalOp γ i δ hδ)^[n] vi) s) atTop (𝓝 (vdev s)) :=
        tendsto_apply_of_tendsto_bm htend s
      exact ge_of_tendsto hpt (Eventually.of_forall fun n ↦ hiter n s)
    exact ⟨hsub, hle, fun μ₀ _ ↦
      integral_mono (vi.integrable μ₀) (vdev.integrable μ₀) hle⟩
  · have h1mγ : 0 < 1 - (G.discount i : ℝ) := sub_pos.mpr (G.discount_lt_one i)
    have hfix : G.correlatedPlayerEvalOperator γ i (G.correlatedStationaryValue γ i) =
        G.correlatedStationaryValue γ i := G.correlatedStationaryValue_fixed γ i
    have hnorm_le : ‖G.correlatedStationaryValue γ i‖ ≤
        (G.playerMDP i).costBound + (G.discount i : ℝ) * ‖G.correlatedStationaryValue γ i‖ := by
      refine BoundedMeasurable.norm_le_iff
        (add_nonneg (G.playerMDP i).costBound_nonneg
          (mul_nonneg (G.discount i).coe_nonneg (norm_nonneg _))) |>.mpr fun s' ↦ ?_
      rw [← congrFun (congrArg DFunLike.coe hfix) s']
      have hq_int : Integrable (fun a ↦ (G.playerMDP i).actionValue
          (G.correlatedStationaryValue γ i) s' a) (γ.kernel s') :=
        (G.stagePayoffCont i (G.correlatedStationaryValue γ i) s').continuous
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc |∫ a, (G.playerMDP i).actionValue (G.correlatedStationaryValue γ i) s' a ∂γ.kernel s'|
          = ‖∫ a, (G.playerMDP i).actionValue (G.correlatedStationaryValue γ i) s' a
              ∂γ.kernel s'‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ a, ‖(G.playerMDP i).actionValue (G.correlatedStationaryValue γ i) s' a‖
              ∂γ.kernel s' := norm_integral_le_integral_norm _
        _ ≤ ∫ _, ((G.playerMDP i).costBound +
              (G.discount i : ℝ) * ‖G.correlatedStationaryValue γ i‖) ∂γ.kernel s' :=
            integral_mono hq_int.norm (integrable_const _) fun a ↦
              Real.norm_eq_abs _ ▸ (G.playerMDP i).abs_actionValue_le _ s' a
        _ = (G.playerMDP i).costBound +
              (G.discount i : ℝ) * ‖G.correlatedStationaryValue γ i‖ := by simp
    have hbd : ‖G.correlatedStationaryValue γ i‖ ≤
        (G.playerMDP i).costBound / (1 - (G.discount i : ℝ)) := by
      rw [le_div_iff₀ h1mγ]; linarith
    exact (BoundedMeasurable.abs_apply_le_norm _ s).trans hbd

/-- **Convex mixtures and MPE embedding for dynamic correlated equilibria (`17.23`,
[aumann1974]).**
1. For any continuation value vector `v : ι → BoundedMeasurable S`, state `s`, and two equilibrium
   distributions `μ₁, μ₂ ∈ G.OneStageCE v s`, every convex mixture `probMix t ht0 ht1 μ₁ μ₂`
   belongs to `G.OneStageCE v s`.
2. Every admissible stationary Markov perfect equilibrium `κ` embeds as a dynamic correlated
   equilibrium `CorrelatedStationaryPolicy.ofStationary κ` with identical values and returns at
   every initial probability measure `μ₀`.
Adapted from [aumann1974] (differs from finite-game CE convexity by working on arbitrary compact
metric Borel product action spaces and linking directly to infinite-horizon MPEs). -/
@[main_result, cite aumann1974 "Section 2, CE convex combinations and MPE embedding"
  (relation := adapted)]
theorem dynamic_ce_mixture_and_mpe_embedding :
    (∀ (v : ι → BoundedMeasurable S) (s : S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
      {μ₁ μ₂ : ProbabilityMeasure (∀ j, A j)},
      μ₁ ∈ G.OneStageCE v s → μ₂ ∈ G.OneStageCE v s →
        probMix t ht0 ht1 μ₁ μ₂ ∈ G.OneStageCE v s) ∧
    (∀ (κ : StationaryProfile ι S A),
      (∀ i s, κ.kernel i s (G.admissible i s) = 1) →
      (∀ i s, G.stationaryValue κ i s =
        (G.bestResponseMDP κ i).optimalValueBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i) s) →
      G.IsMarkovCorrelatedEquilibrium (CorrelatedStationaryPolicy.ofStationary κ) ∧
      (∀ (i : ι) (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
        G.correlatedPlayerReturn (CorrelatedHistoryPolicy.ofCorrelatedStationary
          (CorrelatedStationaryPolicy.ofStationary κ)) i μ₀ =
          G.playerReturn (stationaryHistoryProfile κ) i μ₀)) := by
  refine ⟨fun v s _ ht0 ht1 _ _ h1 h2 ↦
    (G.one_stage_correlated_eq_convex_compact v s).1 ht0 ht1 h1 h2,
    fun κ hadm hopt ↦ ?_⟩
  have hMPE := G.markov_perfect_embed_correlated_eq κ hadm (fun i ↦ BoundedMeasurable.ext (hopt i))
  refine ⟨hMPE.1, fun i μ₀ _ ↦ ?_⟩
  exact hMPE.2.2.2 i μ₀

end DynamicCE

/-! ### Part 2: Markov coarse correlated equilibria (`17.24`) -/

section MarkovCCE

/-- One-stage coarse-correlated equilibrium distributions at state `s` for continuation value
vector `v`: supported on the joint admissible sets and obeying every unconditional admissible
action deviation `a' ∈ G.admissible i s`. -/
def OneStageCCE (v : ι → BoundedMeasurable S) (s : S) : Set (ProbabilityMeasure (∀ j, A j)) :=
  {μ | (μ : Measure (∀ j, A j)) (Set.univ.pi fun j ↦ G.admissible j s) = 1 ∧
    ∀ (i : ι) (a' : A i), a' ∈ G.admissible i s →
      ∫ a, (G.playerMDP i).actionValue (v i) s a ∂(μ : Measure (∀ j, A j)) ≤
        ∫ a, (G.playerMDP i).actionValue (v i) s
          (Function.update a i a') ∂(μ : Measure (∀ j, A j))}

/-- Deviated Bellman evaluation operator for player `i` applying an unconditional Markov deviation
kernel `σ : Kernel S (A i)` independently of the recommendation drawn from `γ`. -/
noncomputable def cceDevEvalOp (γ : CorrelatedStationaryPolicy ι S A) (i : ι)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] (v : BoundedMeasurable S) : BoundedMeasurable S where
  toFun s := ∫ ai, (∫ a, (G.playerMDP i).actionValue v s (Function.update a i ai) ∂γ.kernel s)
    ∂σ s
  measurable_toFun := by
    have hm_int : Measurable (fun p : S × (∀ j, A j) ↦ ∫ s', v s' ∂G.transition p) :=
      ((v.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × (∀ j, A j)))).integral_kernel_prod_right'
          (κ := G.transition)).measurable
    have hq_meas : Measurable (Function.uncurry fun s a ↦ (G.playerMDP i).actionValue v s a) :=
      (G.measurable_cost i).add (hm_int.const_mul _)
    have hm_arg : Measurable (fun p : (S × A i) × (∀ j, A j) ↦
        (p.1.1, Function.update p.2 i p.1.2)) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun j ↦ by
        by_cases h : j = i
        · subst h; simp only [Function.update_self]
          exact measurable_snd.comp measurable_fst
        · simp only [Function.update_of_ne h]
          exact (measurable_pi_apply j).comp measurable_snd)
    have hm_inner : Measurable (fun p : (S × A i) × (∀ j, A j) ↦
        (G.playerMDP i).actionValue v p.1.1 (Function.update p.2 i p.1.2)) :=
      hq_meas.comp hm_arg
    have hm_outer : Measurable (fun p : S × A i ↦
        ∫ a, (G.playerMDP i).actionValue v p.1 (Function.update a i p.2) ∂γ.kernel p.1) :=
      (hm_inner.stronglyMeasurable.integral_kernel_prod_right'
        (κ := γ.kernel.comap Prod.fst measurable_fst)).measurable
    exact (hm_outer.stronglyMeasurable.integral_kernel_prod_right' (κ := σ)).measurable
  exists_bound := by
    refine ⟨(G.playerMDP i).costBound + (G.discount i : ℝ) * ‖v‖, fun s ↦ ?_⟩
    have hbd_in : ∀ ai, |∫ a, (G.playerMDP i).actionValue v s (Function.update a i ai)
        ∂γ.kernel s| ≤ (G.playerMDP i).costBound + (G.discount i : ℝ) * ‖v‖ := fun ai ↦ by
      have hc : Continuous (fun a : ∀ j, A j ↦
          (G.playerMDP i).actionValue v s (Function.update a i ai)) :=
        (G.stagePayoffCont i v s).continuous.comp (continuous_pi fun j ↦ by
          by_cases h : j = i
          · subst h; simp only [Function.update_self]; exact continuous_const
          · simp only [Function.update_of_ne h]; exact continuous_apply j)
      have hi : Integrable (fun a : ∀ j, A j ↦
          (G.playerMDP i).actionValue v s (Function.update a i ai)) (γ.kernel s) :=
        hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc |∫ a, (G.playerMDP i).actionValue v s (Function.update a i ai) ∂γ.kernel s|
          = ‖∫ a, (G.playerMDP i).actionValue v s (Function.update a i ai) ∂γ.kernel s‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ a, ‖(G.playerMDP i).actionValue v s (Function.update a i ai)‖ ∂γ.kernel s :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _, ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖v‖) ∂γ.kernel s :=
            integral_mono hi.norm (integrable_const _) fun a ↦ by
              rw [Real.norm_eq_abs]; exact (G.playerMDP i).abs_actionValue_le v s _
        _ = (G.playerMDP i).costBound + (G.discount i : ℝ) * ‖v‖ := by simp
    have hmeas_in : Measurable (fun ai : A i ↦
        ∫ a, (G.playerMDP i).actionValue v s (Function.update a i ai) ∂γ.kernel s) := by
      have hm_p : Measurable (fun p : A i × (∀ j, A j) ↦
          (G.playerMDP i).actionValue v s (Function.update p.2 i p.1)) :=
        (G.stagePayoffCont i v s).continuous.measurable.comp (measurable_pi_iff.mpr fun j ↦ by
          by_cases h : j = i
          · subst h; simp only [Function.update_self]; exact measurable_fst
          · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_snd)
      exact (hm_p.stronglyMeasurable.integral_kernel_prod_right'
        (κ := Kernel.const (A i) (γ.kernel s))).measurable
    have hi_out : Integrable (fun ai : A i ↦
        ∫ a, (G.playerMDP i).actionValue v s (Function.update a i ai) ∂γ.kernel s) (σ s) :=
      Integrable.of_bound hmeas_in.aestronglyMeasurable
        ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖v‖)
        (ae_of_all _ fun ai ↦ Real.norm_eq_abs _ ▸ hbd_in ai)
    calc |∫ ai, ∫ a, (G.playerMDP i).actionValue v s (Function.update a i ai) ∂γ.kernel s ∂σ s|
        = ‖∫ ai, ∫ a, (G.playerMDP i).actionValue v s (Function.update a i ai)
            ∂γ.kernel s ∂σ s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ai, ‖∫ a, (G.playerMDP i).actionValue v s (Function.update a i ai)
            ∂γ.kernel s‖ ∂σ s := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖v‖) ∂σ s :=
          integral_mono hi_out.norm (integrable_const _) fun ai ↦ Real.norm_eq_abs _ ▸ hbd_in ai
      _ = (G.playerMDP i).costBound + (G.discount i : ℝ) * ‖v‖ := by simp

/-- Strict `(G.discount i)`-contraction of `cceDevEvalOp`. -/
theorem cce_dev_eval_op_contracting (γ : CorrelatedStationaryPolicy ι S A) (i : ι)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] :
    ContractingWith (G.discount i) (G.cceDevEvalOp γ i σ) := by
  refine ⟨G.discount_lt_one i, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm (a := v) (b := w),
    BoundedMeasurable.dist_le_iff (mul_nonneg (G.discount i).coe_nonneg (norm_nonneg (v - w)))]
  intro s
  have hinner_diff : ∀ ai : A i,
      |(∫ a, (G.playerMDP i).actionValue v s (Function.update a i ai) ∂γ.kernel s) -
        (∫ a, (G.playerMDP i).actionValue w s (Function.update a i ai) ∂γ.kernel s)| ≤
      (G.discount i : ℝ) * ‖v - w‖ := fun ai ↦ by
    have hcv : Continuous (fun a : ∀ j, A j ↦
        (G.playerMDP i).actionValue v s (Function.update a i ai)) :=
      (G.stagePayoffCont i v s).continuous.comp (continuous_pi fun j ↦ by
        by_cases h : j = i
        · subst h; simp only [Function.update_self]; exact continuous_const
        · simp only [Function.update_of_ne h]; exact continuous_apply j)
    have hcw : Continuous (fun a : ∀ j, A j ↦
        (G.playerMDP i).actionValue w s (Function.update a i ai)) :=
      (G.stagePayoffCont i w s).continuous.comp (continuous_pi fun j ↦ by
        by_cases h : j = i
        · subst h; simp only [Function.update_self]; exact continuous_const
        · simp only [Function.update_of_ne h]; exact continuous_apply j)
    have hv : Integrable (fun a : ∀ j, A j ↦
        (G.playerMDP i).actionValue v s (Function.update a i ai)) (γ.kernel s) :=
      hcv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hw : Integrable (fun a : ∀ j, A j ↦
        (G.playerMDP i).actionValue w s (Function.update a i ai)) (γ.kernel s) :=
      hcw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hv hw]
    calc |∫ a, _ ∂γ.kernel s| = ‖∫ a, _ ∂γ.kernel s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ a, ‖(G.playerMDP i).actionValue v s (Function.update a i ai) -
            (G.playerMDP i).actionValue w s (Function.update a i ai)‖ ∂γ.kernel s :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, ((G.discount i : ℝ) * ‖v - w‖) ∂γ.kernel s :=
          integral_mono (hv.sub hw).norm (integrable_const _) fun a ↦ by
            rw [Real.norm_eq_abs]; exact (G.playerMDP i).abs_actionValue_sub_le v w s _
      _ = (G.discount i : ℝ) * ‖v - w‖ := by simp
  have hm_out (u : BoundedMeasurable S) : Measurable (fun ai : A i ↦
      ∫ a, (G.playerMDP i).actionValue u s (Function.update a i ai) ∂γ.kernel s) := by
    have hm_p : Measurable (fun p : A i × (∀ j, A j) ↦
        (G.playerMDP i).actionValue u s (Function.update p.2 i p.1)) :=
      (G.stagePayoffCont i u s).continuous.measurable.comp (measurable_pi_iff.mpr fun j ↦ by
        by_cases h : j = i
        · subst h; simp only [Function.update_self]; exact measurable_fst
        · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_snd)
    exact (hm_p.stronglyMeasurable.integral_kernel_prod_right'
      (κ := Kernel.const (A i) (γ.kernel s))).measurable
  have hbd_out (u : BoundedMeasurable S) : Integrable (fun ai : A i ↦
      ∫ a, (G.playerMDP i).actionValue u s (Function.update a i ai) ∂γ.kernel s) (σ s) := by
    refine Integrable.of_bound (hm_out u).aestronglyMeasurable
      ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖u‖) (ae_of_all _ fun ai ↦ ?_)
    have hc : Continuous (fun a : ∀ j, A j ↦
        (G.playerMDP i).actionValue u s (Function.update a i ai)) :=
      (G.stagePayoffCont i u s).continuous.comp (continuous_pi fun j ↦ by
        by_cases h : j = i
        · subst h; simp only [Function.update_self]; exact continuous_const
        · simp only [Function.update_of_ne h]; exact continuous_apply j)
    have hi : Integrable (fun a : ∀ j, A j ↦
        (G.playerMDP i).actionValue u s (Function.update a i ai)) (γ.kernel s) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc ‖∫ a, _ ∂γ.kernel s‖ ≤ ∫ a, ‖_‖ ∂γ.kernel s := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖u‖) ∂γ.kernel s :=
          integral_mono hi.norm (integrable_const _) fun a ↦
            Real.norm_eq_abs _ ▸ (G.playerMDP i).abs_actionValue_le u s _
      _ = (G.playerMDP i).costBound + (G.discount i : ℝ) * ‖u‖ := by simp
  change |(∫ ai, _ ∂σ s) - (∫ ai, _ ∂σ s)| ≤ _
  rw [← integral_sub (hbd_out v) (hbd_out w)]
  calc |∫ ai, _ ∂σ s| = ‖∫ ai, _ ∂σ s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ai, ‖_‖ ∂σ s := norm_integral_le_integral_norm _
    _ ≤ ∫ _, ((G.discount i : ℝ) * ‖v - w‖) ∂σ s :=
        integral_mono ((hbd_out v).sub (hbd_out w)).norm (integrable_const _) fun ai ↦
          Real.norm_eq_abs _ ▸ hinner_diff ai
    _ = (G.discount i : ℝ) * ‖v - w‖ := by simp

/-- **Multi-stage deviation blocking for Markov coarse correlated equilibria (`17.24`,
[aumann1974]).**
If `G.IsMarkovCoarseCorrelatedEquilibrium γ`, then for every player `i` and every admissible
unconditional Markov deviation kernel `σ : Kernel S (A i)`:
1. Player `i`'s correlated value `v_i = G.correlatedStationaryValue γ i` is a Bellman subsolution
   against `cceDevEvalOp γ i σ`.
2. By contraction monotonicity, `v_i s ≤ v_i^{γ, σ}(s)` at every state `s` and
   `∫ s, v_i s ∂μ₀ ≤ ∫ s, v_i^{γ, σ} s ∂μ₀` for every initial probability measure `μ₀`.
Adapted from [aumann1974] (differs from static CCE by proving global infinite-horizon resistance to
unconditional randomized Markov deviations on arbitrary measurable state spaces). -/
@[main_result, cite aumann1974 "Section 2, Markov CCE multi-stage optimality" (relation := adapted)]
theorem markov_cce_blocks_multistage_deviations
    (γ : CorrelatedStationaryPolicy ι S A) (hcce : G.IsMarkovCoarseCorrelatedEquilibrium γ)
    (i : ι) (σ : Kernel S (A i)) [IsMarkovKernel σ]
    (hσ : ∀ s, σ s (G.admissible i s) = 1) :
    let vi := G.correlatedStationaryValue γ i
    let vdev := (G.cce_dev_eval_op_contracting γ i σ).fixedPoint (G.cceDevEvalOp γ i σ)
    (∀ s, vi s ≤ G.cceDevEvalOp γ i σ vi s) ∧
    (∀ s, vi s ≤ vdev s) ∧
    (∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀], ∫ s, vi s ∂μ₀ ≤ ∫ s, vdev s ∂μ₀) := by
  intro vi vdev
  have hsub : ∀ s, vi s ≤ G.cceDevEvalOp γ i σ vi s := fun s ↦ by
    have hfix : G.correlatedPlayerEvalOperator γ i vi s = vi s :=
      congrFun (congrArg DFunLike.coe (G.correlatedStationaryValue_fixed γ i)) s
    have hmeas_in : Measurable (fun ai : A i ↦
        ∫ a, (G.playerMDP i).actionValue vi s (Function.update a i ai) ∂γ.kernel s) := by
      have hm_p : Measurable (fun p : A i × (∀ j, A j) ↦
          (G.playerMDP i).actionValue vi s (Function.update p.2 i p.1)) :=
        (G.stagePayoffCont i vi s).continuous.measurable.comp (measurable_pi_iff.mpr fun j ↦ by
          by_cases h : j = i
          · subst h; simp only [Function.update_self]; exact measurable_fst
          · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_snd)
      exact (hm_p.stronglyMeasurable.integral_kernel_prod_right'
        (κ := Kernel.const (A i) (γ.kernel s))).measurable
    have hi_out : Integrable (fun ai : A i ↦
        ∫ a, (G.playerMDP i).actionValue vi s (Function.update a i ai) ∂γ.kernel s) (σ s) := by
      refine Integrable.of_bound hmeas_in.aestronglyMeasurable
        ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖vi‖) (ae_of_all _ fun ai ↦ ?_)
      have hc : Continuous (fun a : ∀ j, A j ↦
          (G.playerMDP i).actionValue vi s (Function.update a i ai)) :=
        (G.stagePayoffCont i vi s).continuous.comp (continuous_pi fun j ↦ by
          by_cases h : j = i
          · subst h; simp only [Function.update_self]; exact continuous_const
          · simp only [Function.update_of_ne h]; exact continuous_apply j)
      have hi : Integrable (fun a : ∀ j, A j ↦
          (G.playerMDP i).actionValue vi s (Function.update a i ai)) (γ.kernel s) :=
        hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc ‖∫ a, _ ∂γ.kernel s‖ ≤ ∫ a, ‖_‖ ∂γ.kernel s := norm_integral_le_integral_norm _
        _ ≤ ∫ _, ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖vi‖) ∂γ.kernel s :=
            integral_mono hi.norm (integrable_const _) fun a ↦
              Real.norm_eq_abs _ ▸ (G.playerMDP i).abs_actionValue_le vi s _
        _ = (G.playerMDP i).costBound + (G.discount i : ℝ) * ‖vi‖ := by simp
    have hae : ∀ᵐ ai ∂σ s, ai ∈ G.admissible i s := by
      rw [ae_iff, show {ai | ai ∉ G.admissible i s} = (G.admissible i s)ᶜ from rfl,
        measure_compl (G.isCompact_admissible i s).isClosed.measurableSet (measure_ne_top _ _),
        hσ s, measure_univ, tsub_self]
    have hmono := integral_mono_ae (integrable_const (vi s)) hi_out (by
      filter_upwards [hae] with ai hai
      rw [← hfix]; exact hcce.2 i s ai hai)
    change vi s ≤ ∫ ai, (∫ a, (G.playerMDP i).actionValue vi s
      (Function.update a i ai) ∂γ.kernel s) ∂σ s
    simpa only [integral_const, probReal_univ, one_smul] using hmono
  have hmono_op : ∀ {v w : BoundedMeasurable S}, (∀ s, v s ≤ w s) →
      ∀ s, G.cceDevEvalOp γ i σ v s ≤ G.cceDevEvalOp γ i σ w s := by
    intro v w hvw s
    have hpt : ∀ ai : A i,
        ∫ a, (G.playerMDP i).actionValue v s (Function.update a i ai) ∂γ.kernel s ≤
        ∫ a, (G.playerMDP i).actionValue w s (Function.update a i ai) ∂γ.kernel s := fun ai ↦ by
      have hcv : Continuous (fun a : ∀ j, A j ↦
          (G.playerMDP i).actionValue v s (Function.update a i ai)) :=
        (G.stagePayoffCont i v s).continuous.comp (continuous_pi fun j ↦ by
          by_cases h : j = i
          · subst h; simp only [Function.update_self]; exact continuous_const
          · simp only [Function.update_of_ne h]; exact continuous_apply j)
      have hcw : Continuous (fun a : ∀ j, A j ↦
          (G.playerMDP i).actionValue w s (Function.update a i ai)) :=
        (G.stagePayoffCont i w s).continuous.comp (continuous_pi fun j ↦ by
          by_cases h : j = i
          · subst h; simp only [Function.update_self]; exact continuous_const
          · simp only [Function.update_of_ne h]; exact continuous_apply j)
      refine integral_mono
        (hcv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hcw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun a ↦ ?_
      change G.cost i s _ + (G.discount i : ℝ) * ∫ s', v s' ∂G.transition _ ≤
        G.cost i s _ + (G.discount i : ℝ) * ∫ s', w s' ∂G.transition _
      refine add_le_add_right (mul_le_mul_of_nonneg_left
        (integral_mono (v.integrable _) (w.integrable _) hvw) (G.discount i).coe_nonneg) _
    have hbd_out (u : BoundedMeasurable S) : Integrable (fun ai : A i ↦
        ∫ a, (G.playerMDP i).actionValue u s (Function.update a i ai) ∂γ.kernel s) (σ s) := by
      have hm_p : Measurable (fun p : A i × (∀ j, A j) ↦
          (G.playerMDP i).actionValue u s (Function.update p.2 i p.1)) :=
        (G.stagePayoffCont i u s).continuous.measurable.comp (measurable_pi_iff.mpr fun j ↦ by
          by_cases h : j = i
          · subst h; simp only [Function.update_self]; exact measurable_fst
          · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_snd)
      refine Integrable.of_bound (hm_p.stronglyMeasurable.integral_kernel_prod_right'
        (κ := Kernel.const (A i) (γ.kernel s))).aestronglyMeasurable
        ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖u‖) (ae_of_all _ fun ai ↦ ?_)
      have hc : Continuous (fun a : ∀ j, A j ↦
          (G.playerMDP i).actionValue u s (Function.update a i ai)) :=
        (G.stagePayoffCont i u s).continuous.comp (continuous_pi fun j ↦ by
          by_cases h : j = i
          · subst h; simp only [Function.update_self]; exact continuous_const
          · simp only [Function.update_of_ne h]; exact continuous_apply j)
      have hi : Integrable (fun a : ∀ j, A j ↦
          (G.playerMDP i).actionValue u s (Function.update a i ai)) (γ.kernel s) :=
        hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc ‖∫ a, _ ∂γ.kernel s‖ ≤ ∫ a, ‖_‖ ∂γ.kernel s := norm_integral_le_integral_norm _
        _ ≤ ∫ _, ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖u‖) ∂γ.kernel s :=
            integral_mono hi.norm (integrable_const _) fun a ↦
              Real.norm_eq_abs _ ▸ (G.playerMDP i).abs_actionValue_le u s _
        _ = (G.playerMDP i).costBound + (G.discount i : ℝ) * ‖u‖ := by simp
    exact integral_mono (hbd_out v) (hbd_out w) hpt
  have hiter : ∀ n s, vi s ≤ ((G.cceDevEvalOp γ i σ)^[n] vi) s := fun n ↦ by
    induction n with
    | zero => intro s; exact le_rfl
    | succ n ih =>
      intro s; rw [Function.iterate_succ_apply']
      exact (hsub s).trans (hmono_op ih s)
  have hle : ∀ s, vi s ≤ vdev s := fun s ↦ by
    have htend := (G.cce_dev_eval_op_contracting γ i σ).tendsto_iterate_fixedPoint vi
    have hpt : Tendsto (fun n ↦ ((G.cceDevEvalOp γ i σ)^[n] vi) s) atTop (𝓝 (vdev s)) :=
      tendsto_apply_of_tendsto_bm htend s
    exact ge_of_tendsto hpt (Eventually.of_forall fun n ↦ hiter n s)
  exact ⟨hsub, hle, fun μ₀ _ ↦
    integral_mono (vi.integrable μ₀) (vdev.integrable μ₀) hle⟩

/-- **Convexity, weak compactness, and CE inclusion for one-stage Markov CCE (`17.24`,
[aumann1974]).**
At every state `s` and for every continuation value vector `v : ι → BoundedMeasurable S`:
1. `G.OneStageCE v s ⊆ G.OneStageCCE v s`.
2. `G.OneStageCCE v s` is convex under `probMix`.
3. `G.OneStageCCE v s` is weakly compact in `ProbabilityMeasure (∀ j, A j)`.
Adapted from [aumann1974] (differs from finite-game CCE polytopes by proving convexity and weak
compactness on arbitrary compact metric Borel product action spaces). -/
@[main_result, cite aumann1974 "Section 2, convexity and compactness of one-stage CCE"
  (relation := adapted)]
theorem markov_cce_one_stage_convex_compact (v : ι → BoundedMeasurable S) (s : S) :
    G.OneStageCE v s ⊆ G.OneStageCCE v s ∧
    (∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {μ₁ μ₂ : ProbabilityMeasure (∀ j, A j)},
      μ₁ ∈ G.OneStageCCE v s → μ₂ ∈ G.OneStageCCE v s →
        probMix t ht0 ht1 μ₁ μ₂ ∈ G.OneStageCCE v s) ∧
    IsCompact (G.OneStageCCE v s) := by
  let K : Set (∀ j, A j) := Set.univ.pi fun j ↦ G.admissible j s
  have hK_closed : IsClosed K := (G.isCompact_joint_admissible s).isClosed
  have hK_ne : K.Nonempty := ⟨fun j ↦ (G.nonempty_admissible j s).choose,
    fun j _ ↦ (G.nonempty_admissible j s).choose_spec⟩
  have hsub : G.OneStageCE v s ⊆ G.OneStageCCE v s := fun μ hμ ↦
    ⟨hμ.1, fun i a' ha' ↦ hμ.2 i (fun _ ↦ a') continuous_const (fun _ ↦ ha')⟩
  have hconv : ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {μ₁ μ₂ : ProbabilityMeasure (∀ j, A j)},
      μ₁ ∈ G.OneStageCCE v s → μ₂ ∈ G.OneStageCCE v s →
        probMix t ht0 ht1 μ₁ μ₂ ∈ G.OneStageCCE v s := by
    intro t ht0 ht1 μ₁ μ₂ h1 h2
    refine ⟨?_, fun i a' ha' ↦ ?_⟩
    · rw [probMix_toMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        smul_eq_mul, smul_eq_mul, h1.1, h2.1, mul_one, mul_one,
        ← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1)]; simp
    · have hql : Continuous (fun a : ∀ j, A j ↦ (G.playerMDP i).actionValue (v i) s a) :=
        (G.stagePayoffCont i (v i) s).continuous
      have hqr : Continuous (fun a : ∀ j, A j ↦
          (G.playerMDP i).actionValue (v i) s (Function.update a i a')) :=
        hql.comp (continuous_pi fun j ↦ by
          by_cases h : j = i
          · subst h; simp only [Function.update_self]; exact continuous_const
          · simp only [Function.update_of_ne h]; exact continuous_apply j)
      rw [integral_probMix t ht0 ht1 μ₁ μ₂
            (hql.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (hql.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
          integral_probMix t ht0 ht1 μ₁ μ₂
            (hqr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (hqr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      have h1i := mul_le_mul_of_nonneg_left (h1.2 i a' ha') ht0
      have h2i := mul_le_mul_of_nonneg_left (h2.2 i a' ha') (sub_nonneg.mpr ht1)
      linarith
  have hcont_int (f : ContinuousMap (∀ j, A j) ℝ) :
      Continuous (fun μ : ProbabilityMeasure (∀ j, A j) ↦ ∫ a, f a ∂(μ : Measure (∀ j, A j))) := by
    let fb : BoundedContinuousFunction (∀ j, A j) ℝ := BoundedContinuousFunction.mkOfCompact f
    exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction fb
  have hsupp_iff (μ : ProbabilityMeasure (∀ j, A j)) :
      (μ : Measure (∀ j, A j)) K = 1 ↔
        ∫ x, Metric.infDist x K ∂(μ : Measure (∀ j, A j)) = 0 := by
    have hc_d : Continuous (fun x : ∀ j, A j ↦ Metric.infDist x K) :=
      Metric.continuous_infDist_pt K
    have hi_d : Integrable (fun x : ∀ j, A j ↦ Metric.infDist x K) (μ : Measure (∀ j, A j)) :=
      hc_d.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_eq_zero_iff_of_nonneg (fun x ↦ Metric.infDist_nonneg) hi_d]
    have hzero_iff (x : ∀ j, A j) : Metric.infDist x K = 0 ↔ x ∈ K :=
      hK_closed.mem_iff_infDist_zero hK_ne |>.symm
    constructor
    · intro h1
      have hae : ∀ᵐ x ∂(μ : Measure (∀ j, A j)), x ∈ K := by
        rw [ae_iff, show {x | x ∉ K} = Kᶜ from rfl,
          measure_compl hK_closed.measurableSet (measure_ne_top _ _), h1, measure_univ, tsub_self]
      filter_upwards [hae] with x hx; exact (hzero_iff x).mpr hx
    · intro hae
      have hmem : ∀ᵐ x ∂(μ : Measure (∀ j, A j)), x ∈ K := hae.mono fun x hx ↦ (hzero_iff x).mp hx
      have hcompl : (μ : Measure (∀ j, A j)) Kᶜ = 0 := by rwa [ae_iff] at hmem
      have hunion := measure_add_measure_compl hK_closed.measurableSet (μ := (μ : Measure _))
      rw [hcompl, add_zero, measure_univ] at hunion; exact hunion
  have hclosed : IsClosed (G.OneStageCCE v s) := by
    have heq : G.OneStageCCE v s =
        {μ : ProbabilityMeasure (∀ j, A j) |
          ∫ x, Metric.infDist x K ∂(μ : Measure (∀ j, A j)) = 0} ∩
        ⋂ (i : ι) (a' : G.admissible i s),
          {μ : ProbabilityMeasure (∀ j, A j) |
            ∫ a, (G.playerMDP i).actionValue (v i) s a ∂(μ : Measure (∀ j, A j)) ≤
            ∫ a, (G.playerMDP i).actionValue (v i) s
              (Function.update a i a'.1) ∂(μ : Measure (∀ j, A j))} := by
      ext μ
      simp only [OneStageCCE, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(hsupp_iff μ).mp h1, fun i a' ↦ h2 i a'.1 a'.2⟩
      · rintro ⟨h1, h2⟩; exact ⟨(hsupp_iff μ).mpr h1, fun i a' ha' ↦ h2 i ⟨a', ha'⟩⟩
    rw [heq]
    refine (isClosed_eq (hcont_int ⟨_, Metric.continuous_infDist_pt K⟩) continuous_const).inter ?_
    refine isClosed_iInter fun i ↦ isClosed_iInter fun a' ↦ ?_
    have hql : Continuous (fun a : ∀ j, A j ↦ (G.playerMDP i).actionValue (v i) s a) :=
      (G.stagePayoffCont i (v i) s).continuous
    have hqr : Continuous (fun a : ∀ j, A j ↦
        (G.playerMDP i).actionValue (v i) s (Function.update a i a'.1)) :=
      hql.comp (continuous_pi fun j ↦ by
        by_cases h : j = i
        · subst h; simp only [Function.update_self]; exact continuous_const
        · simp only [Function.update_of_ne h]; exact continuous_apply j)
    exact isClosed_le (hcont_int ⟨_, hql⟩) (hcont_int ⟨_, hqr⟩)
  exact ⟨hsub, hconv, hclosed.isCompact⟩

end MarkovCCE

/-! ### Part 3: Markov potential games on general `GeneralMarkovGame` (`17.27`) -/

section GeneralMarkovPotential

/-- Exact Markov potential property for a `GeneralMarkovGame` at initial law `μ₀`: every
admissible unilateral stationary deviation changes player `i`'s discounted expected return by the
exact same amount as the common potential functional `Φ`. -/
def IsGeneralMarkovPotential (Φ : StationaryProfile ι S A → ℝ) (μ₀ : Measure S) : Prop :=
  ∀ (κ : StationaryProfile ι S A) (i : ι) (σ : Kernel S (A i)) [IsMarkovKernel σ],
    (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
    (∀ s, σ s (G.admissible i s) = 1) →
    G.playerReturn (stationaryHistoryProfile (updateStationary κ i σ)) i μ₀ -
      G.playerReturn (stationaryHistoryProfile κ) i μ₀ =
    Φ (updateStationary κ i σ) - Φ κ

/-- Uniform (statewise) Markov potential property: every admissible unilateral stationary deviation
changes player `i`'s bounded measurable value function identically to `Ψ`. -/
def IsUniformMarkovPotential (Ψ : StationaryProfile ι S A → BoundedMeasurable S) : Prop :=
  ∀ (κ : StationaryProfile ι S A) (i : ι) (σ : Kernel S (A i)) [IsMarkovKernel σ],
    (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
    (∀ s, σ s (G.admissible i s) = 1) →
    ∀ s : S, G.stationaryValue (updateStationary κ i σ) i s - G.stationaryValue κ i s =
      Ψ (updateStationary κ i σ) s - Ψ κ s

/-- **Potential-game Nash-gap identity and full-history equilibrium optimality (`17.27`,
[monderer1996], [leonardos2022]).**
On an arbitrary `GeneralMarkovGame ι S A` (arbitrary measurable state space `S` and state-dependent
compact metric Borel action spaces `A i`), let `Φ` be an exact Markov potential at initial law
`μ₀`. Then:
1. Every admissible unilateral stationary deviation yields return improvement equal to the exact
   potential drop `Φ κ - Φ (updateStationary κ i σ)`.
2. Every admissible global minimizer of `Φ` over admissible stationary profiles is a **full-history
   policy-space Nash equilibrium** (`G.IsFullHistoryPolicySpaceNash μ₀ κ`) and hence also a
   stationary policy-space Nash equilibrium.
Adapted from [monderer1996] (differs from finite static potential games by operating on dynamic
discounted stochastic games with arbitrary measurable state spaces and upgrading global potential
minimizers to full-history behavioral Nash equilibria). -/
@[main_result, cite monderer1996 "Section 2, exact potential games and equilibrium optimality"
  (relation := adapted)]
theorem general_mpg_nash_gap_eq_potential_drop
    (Φ : StationaryProfile ι S A → ℝ) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (hpot : G.IsGeneralMarkovPotential Φ μ₀) :
    (∀ (κ : StationaryProfile ι S A) (i : ι) (σ : Kernel S (A i)) [IsMarkovKernel σ],
      (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
      (∀ s, σ s (G.admissible i s) = 1) →
      G.playerReturn (stationaryHistoryProfile κ) i μ₀ -
        G.playerReturn (stationaryHistoryProfile (updateStationary κ i σ)) i μ₀ =
      Φ κ - Φ (updateStationary κ i σ)) ∧
    (∀ κ : StationaryProfile ι S A,
      (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
      (∀ κ', (∀ j s, κ'.kernel j s (G.admissible j s) = 1) → Φ κ ≤ Φ κ') →
      G.IsFullHistoryPolicySpaceNash μ₀ κ ∧ G.IsStationaryPolicySpaceNash μ₀ κ) := by
  have hdrop : ∀ (κ : StationaryProfile ι S A) (i : ι) (σ : Kernel S (A i)) [IsMarkovKernel σ],
      (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
      (∀ s, σ s (G.admissible i s) = 1) →
      G.playerReturn (stationaryHistoryProfile κ) i μ₀ -
        G.playerReturn (stationaryHistoryProfile (updateStationary κ i σ)) i μ₀ =
      Φ κ - Φ (updateStationary κ i σ) := fun κ i σ _ hadm hσ ↦ by
    linarith [hpot κ i σ hadm hσ]
  refine ⟨hdrop, fun κ hadm hmin ↦ ?_⟩
  have hstat : G.IsStationaryPolicySpaceNash μ₀ κ := by
    refine ⟨hadm, fun i σ _ hσ ↦ ?_⟩
    rw [deviateHistory_stationary_eq']
    have hadm' : ∀ j s, (updateStationary κ i σ).kernel j s (G.admissible j s) = 1 := fun j s ↦ by
      dsimp only [updateStationary]; split_ifs with h
      · subst h; exact hσ s
      · exact hadm j s
    linarith [hdrop κ i σ hadm hσ, hmin (updateStationary κ i σ) hadm']
  have hiff := (G.is_policy_space_nash_iff_induced_mdp_optimal μ₀ κ hadm).1
  exact ⟨hiff.mpr hstat, hstat⟩

/-- **Potential Nash-gap bound and finite improvement property (`17.27`, [leonardos2022],
[monderer1996]).**
On an arbitrary `GeneralMarkovGame ι S A` with exact Markov potential `Φ` bounded below by `Φ_min`
on admissible stationary profiles:
1. Every player's policy-space Nash gap satisfies `G.playerNashGap μ₀ κ i ≤ Φ κ - Φ_min`, and
   hence `G.nashGap μ₀ κ ≤ Fintype.card ι * (Φ κ - Φ_min)`.
2. **Finite improvement property bound:** Along any sequence of admissible stationary profiles
   `κ : ℕ → StationaryProfile ι S A` where each step is a unilateral deviation decreasing player
   `i_k`'s expected cost by at least `ε > 0`, the number of steps satisfies
   `(T : ℝ) * ε ≤ Φ (κ 0) - Φ_min`.
Adapted from [leonardos2022] (differs from finite-action MPG bounds by holding on arbitrary
measurable state spaces and compact metric Borel action spaces). -/
@[main_result, cite leonardos2022 "Proposition 1, MPG Nash gap and finite improvement bound"
  (relation := adapted)]
theorem general_mpg_potential_nash_gap_bound
    (Φ : StationaryProfile ι S A → ℝ) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (hpot : G.IsGeneralMarkovPotential Φ μ₀) {Φ_min : ℝ}
    (hlow : ∀ κ', (∀ j s, κ'.kernel j s (G.admissible j s) = 1) → Φ_min ≤ Φ κ') :
    (∀ κ : StationaryProfile ι S A,
      (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
      (∀ i : ι, G.playerNashGap μ₀ κ i ≤ Φ κ - Φ_min) ∧
      G.nashGap μ₀ κ ≤ (Fintype.card ι : ℝ) * (Φ κ - Φ_min)) ∧
    (∀ (κseq : ℕ → StationaryProfile ι S A) (ε : ℝ) (T : ℕ),
      (∀ k, ∀ j s, (κseq k).kernel j s (G.admissible j s) = 1) →
      (∀ k < T, ∃ (i : ι) (σ : Kernel S (A i)) (_ : IsMarkovKernel σ),
        (∀ s, σ s (G.admissible i s) = 1) ∧
        κseq (k + 1) = updateStationary (κseq k) i σ ∧
        G.playerReturn (stationaryHistoryProfile (κseq (k + 1))) i μ₀ + ε ≤
          G.playerReturn (stationaryHistoryProfile (κseq k)) i μ₀) →
      (T : ℝ) * ε ≤ Φ (κseq 0) - Φ_min) := by
  refine ⟨fun κ hadm ↦ ?_, fun κseq ε T hadm hstep ↦ ?_⟩
  · have hpi : ∀ i : ι, G.playerNashGap μ₀ κ i ≤ Φ κ - Φ_min := fun i ↦ by
      obtain ⟨σ, _, hσadm, hgap_eq⟩ := (G.policy_space_nash_gap_sup_deviations μ₀ κ i).1
      rw [hgap_eq, deviateHistory_stationary_eq']
      have hadm' : ∀ j s, (updateStationary κ i σ).kernel j s (G.admissible j s) = 1 :=
        fun j s ↦ by
          dsimp only [updateStationary]; split_ifs with h
          · subst h; exact hσadm s
          · exact hadm j s
      linarith [hpot κ i σ hadm hσadm, hlow (updateStationary κ i σ) hadm']
    refine ⟨hpi, ?_⟩
    calc G.nashGap μ₀ κ = ∑ i : ι, G.playerNashGap μ₀ κ i := rfl
      _ ≤ ∑ _i : ι, (Φ κ - Φ_min) := Finset.sum_le_sum fun i _ ↦ hpi i
      _ = (Fintype.card ι : ℝ) * (Φ κ - Φ_min) := by simp; ring
  · have htel : Φ (κseq T) + (T : ℝ) * ε ≤ Φ (κseq 0) := by
      induction T with
      | zero => simp
      | succ T ih =>
        obtain ⟨i, σ, _, hσadm, heq, himp⟩ := hstep T (Nat.lt_succ_self T)
        have hpot_k := hpot (κseq T) i σ (hadm T) hσadm
        rw [← heq] at hpot_k
        have ih' := ih fun k hk ↦ hstep k (Nat.lt_trans hk (Nat.lt_succ_self T))
        push_cast; linarith
    linarith [hlow (κseq T) (hadm T)]

/-- **Identical-interest team games and uniform Markov potential optimality (`17.27`,
[monderer1996]).**
1. Every identical-interest (team) `GeneralMarkovGame` with common stage cost `∀ i, G.cost i = c`
   and common discount `∀ i, G.discount i = γ₀` is automatically both a uniform Markov potential
   game (`Ψ κ = G.stationaryValue κ i₀`) and a general Markov potential game
   (`Φ κ = ∫ s, G.stationaryValue κ i₀ s ∂μ₀`).
2. For any uniform Markov potential game `IsUniformMarkovPotential G Ψ`, every admissible global
   statewise minimizer of `Ψ` is a **Markov perfect equilibrium** (and hence embeds into a dynamic
   correlated equilibrium and coarse correlated equilibrium).
Adapted from [monderer1996] (differs from finite identical-interest games by establishing uniform
statewise potential MPE optimality on arbitrary measurable state spaces and compact metric Borel
action spaces). -/
@[main_result, cite monderer1996 "Section 2, team games and uniform Markov potentials"
  (relation := adapted)]
theorem general_mpg_of_common_cost_and_team_opt [Nonempty ι] :
    (∀ (c : S → (∀ i, A i) → ℝ) (γ₀ : NNReal),
      (∀ i, G.cost i = c) → (∀ i, G.discount i = γ₀) →
      let i₀ : ι := Classical.arbitrary ι
      G.IsUniformMarkovPotential (fun κ ↦ G.stationaryValue κ i₀) ∧
      ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
        G.IsGeneralMarkovPotential (fun κ ↦ ∫ s, G.stationaryValue κ i₀ s ∂μ₀) μ₀) ∧
    (∀ [MeasurableSingletonClass S] (Ψ : StationaryProfile ι S A → BoundedMeasurable S),
      G.IsUniformMarkovPotential Ψ →
      ∀ κ : StationaryProfile ι S A,
        (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
        (∀ κ', (∀ j s, κ'.kernel j s (G.admissible j s) = 1) → ∀ s, Ψ κ s ≤ Ψ κ' s) →
        (∀ i s, G.stationaryValue κ i s =
          (G.bestResponseMDP κ i).optimalValueBM
            (G.continuous_bestResponseMDP_cost_right κ i)
            (G.setwiseContinuous_bestResponseMDP κ i) s) ∧
        G.IsMarkovCorrelatedEquilibrium (CorrelatedStationaryPolicy.ofStationary κ)) := by
  refine ⟨fun c γ₀ hc hγ ↦ ?_, fun [MeasurableSingletonClass S] Ψ hΨ κ hadm hmin ↦ ?_⟩
  · intro i₀
    have hval_eq : ∀ (κ : StationaryProfile ι S A) (i : ι),
        G.stationaryValue κ i = G.stationaryValue κ i₀ := fun κ i ↦ by
      refine G.stationaryValue_unique κ i₀ ?_
      have hfix := G.stationaryValue_fixed κ i
      have hop : G.playerEvalOperator κ i₀ = G.playerEvalOperator κ i := by
        funext v; ext s
        change ∫ a, (G.cost i₀ s a + (G.discount i₀ : ℝ) * ∫ s', v s' ∂G.transition (s, a))
            ∂jointStationaryKernel κ s =
          ∫ a, (G.cost i s a + (G.discount i : ℝ) * ∫ s', v s' ∂G.transition (s, a))
            ∂jointStationaryKernel κ s
        simp only [hc, hγ]
      rwa [hop]
    have hunif : G.IsUniformMarkovPotential (fun κ ↦ G.stationaryValue κ i₀) :=
      fun κ i σ _ _ _ s ↦ by rw [hval_eq _ i, hval_eq _ i]
    refine ⟨hunif, fun μ₀ _ κ i σ _ hadm hσ ↦ ?_⟩
    rw [G.stationary_profile_value_eq_bellman_fixed_point _ i μ₀,
      G.stationary_profile_value_eq_bellman_fixed_point _ i μ₀,
      hval_eq _ i, hval_eq _ i]
  · have hMPE : ∀ i s, G.stationaryValue κ i s =
        (G.bestResponseMDP κ i).optimalValueBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i) s := fun i s ↦ by
      have hnash := (G.is_policy_space_nash_iff_induced_mdp_optimal (Measure.dirac s) κ hadm)
      have hstat : G.IsStationaryPolicySpaceNash (Measure.dirac s) κ := by
        refine ⟨hadm, fun j σ _ hσ ↦ ?_⟩
        rw [deviateHistory_stationary_eq',
          G.stationary_profile_value_eq_bellman_fixed_point κ j (Measure.dirac s),
          G.stationary_profile_value_eq_bellman_fixed_point (updateStationary κ j σ) j
            (Measure.dirac s),
          integral_dirac, integral_dirac]
        have hadm' : ∀ l s', (updateStationary κ j σ).kernel l s' (G.admissible l s') = 1 :=
          fun l s' ↦ by
            dsimp only [updateStationary]; split_ifs with h
            · subst h; exact hσ s'
            · exact hadm l s'
        linarith [hΨ κ j σ hadm hσ s, hmin (updateStationary κ j σ) hadm' s]
      have hi := hnash.2.1.mp (hnash.1.mpr hstat) i
      simpa only [integral_dirac] using hi
    exact ⟨hMPE, (G.markov_perfect_embed_correlated_eq κ hadm
      (fun i ↦ BoundedMeasurable.ext (hMPE i))).1⟩

end GeneralMarkovPotential

end OptimizationDynamics.GeneralMarkovGame
