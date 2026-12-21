/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.GeneralMarkovGame
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.Meta.Provenance

/-!
# Independent randomized policies and dynamic correlated equilibria (`17.05`–`17.06`)

Builds directly on `OptimizationDynamics.Game.Stochastic.GeneralMarkovGame` (arbitrary measurable
state space `S`, finite player set `ι`, state-dependent compact metric Borel admissible action
spaces `A i`, and player-specific discounts `discount i < 1`) to formalize:

* **`17.05` (Independent randomized full-history & Markov policies):**
  * `independent_mixed_payoff_multilinear_and_convex`: exact Fubini unilateral factorization in
    player `i`'s mixed strategy, affine/convex-combination linearity, and joint weak-topology
    continuity on `∀ j, ProbabilityMeasure (A j)`.
  * `independent_history_marginal_disintegration`: for any independent full-history profile
    `π : HistoryProfile ι S A`, exact product conditional law on the Ionescu–Tulcea trajectory,
    marginal projection consistency, and iterated-integral stage-cost representation.
* **`17.06` (Correlated joint policies & dynamic correlated / coarse-correlated equilibria):**
  * `CorrelatedStationaryPolicy`, `CorrelatedHistoryPolicy`, `correlatedPlayerEvalOperator`,
    `correlatedStationaryValue`, `correlatedPlayerReturn`.
  * `correlated_stationary_eval_eq_return`: exact evaluation of any correlated stationary Markov
    policy equals `∫ s, G.correlatedStationaryValue γ i s ∂μ₀`.
  * `IsMarkovCorrelatedEquilibrium`, `IsMarkovCoarseCorrelatedEquilibrium`,
    `OneStageCE`, `OneStageMeasCE`.
  * `markov_correlated_eq_implies_coarse_correlated_eq`: every admissible Markov correlated
    equilibrium is a Markov coarse-correlated equilibrium (including randomized unilateral
    stationary deviations).
  * `markov_perfect_embed_correlated_eq`: every admissible stationary Markov perfect equilibrium
    embeds into a Markov correlated equilibrium (hence also a Markov coarse-correlated equilibrium)
    with identical values and returns for every initial probability measure `μ₀`.
  * `one_stage_correlated_eq_convex_compact`: at each state `s` and continuation value vector `v`,
    the set of one-stage correlated equilibrium distributions on `ProbabilityMeasure (∀ j, A j)`
    is convex and weakly compact.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Preorder
open scoped ENNReal NNReal

namespace OptimizationDynamics

namespace GeneralMarkovGame

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace S]
  [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]

/-! ### Part 1: Independent randomized policies (`17.05`) -/

section IndependentPolicies

/-- Convex mixture of two probability measures on a measurable space. -/
noncomputable def probMix {α : Type*} [MeasurableSpace α]
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (μ₁ μ₂ : ProbabilityMeasure α) : ProbabilityMeasure α :=
  ⟨ENNReal.ofReal t • (μ₁ : Measure α) + ENNReal.ofReal (1 - t) • (μ₂ : Measure α), by
    refine ⟨?_⟩
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1)]
    simp⟩

lemma probMix_toMeasure {α : Type*} [MeasurableSpace α]
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (μ₁ μ₂ : ProbabilityMeasure α) :
    ((probMix t ht0 ht1 μ₁ μ₂ : ProbabilityMeasure α) : Measure α) =
      ENNReal.ofReal t • (μ₁ : Measure α) + ENNReal.ofReal (1 - t) • (μ₂ : Measure α) := rfl

lemma integral_probMix {α : Type*} [MeasurableSpace α]
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (μ₁ μ₂ : ProbabilityMeasure α)
    {f : α → ℝ} (h1 : Integrable f (μ₁ : Measure α)) (h2 : Integrable f (μ₂ : Measure α)) :
    ∫ x, f x ∂(probMix t ht0 ht1 μ₁ μ₂ : Measure α) =
      t * ∫ x, f x ∂(μ₁ : Measure α) + (1 - t) * ∫ x, f x ∂(μ₂ : Measure α) := by
  rw [probMix_toMeasure,
    integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
      (h2.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1),
    smul_eq_mul, smul_eq_mul]

omit [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)] in
/-- Product-measure factorization of replacing player `i`'s marginal by `ν` as a pushforward of
`ν.prod (Measure.pi μ)`. -/
lemma measure_pi_update_eq_map_prod
    (μ : ∀ j, Measure (A j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : ι) (ν : Measure (A i)) [IsProbabilityMeasure ν] :
    Measure.pi (Function.update μ i ν) =
      (ν.prod (Measure.pi μ)).map (fun p : A i × (∀ j, A j) ↦ Function.update p.2 i p.1) := by
  have hm_upd : Measurable (fun p : A i × (∀ j, A j) ↦ Function.update p.2 i p.1) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases h : j = i
      · subst h; simp only [Function.update_self]; exact measurable_fst
      · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_snd
  have : ∀ j, IsProbabilityMeasure (Function.update μ i ν j) := fun j ↦ by
    by_cases h : j = i
    · subst h; simp only [Function.update_self]; infer_instance
    · rw [Function.update_of_ne h]; infer_instance
  refine Measure.pi_eq (μ := Function.update μ i ν) fun t ht ↦ ?_
  rw [Measure.map_apply hm_upd (MeasurableSet.univ_pi ht)]
  have hpre : (fun p : A i × (∀ j, A j) ↦ Function.update p.2 i p.1) ⁻¹' Set.univ.pi t =
      t i ×ˢ Set.univ.pi (Function.update t i Set.univ) := by
    ext ⟨ai, b⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa only [Function.update_self] using h i, fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa only [Function.update_of_ne hj] using h j
    · rintro ⟨hi, hb⟩ j
      by_cases hj : j = i
      · subst hj; simpa only [Function.update_self] using hi
      · simpa only [Function.update_of_ne hj] using hb j
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hsplit : (∏ j : ι, μ j (Function.update t i Set.univ j)) =
      ∏ j ∈ Finset.univ.erase i, μ j (t j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self, measure_univ, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsplit, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

variable (G : GeneralMarkovGame ι S A)

/-- Dirac probability measure on a measurable space. -/
noncomputable def diracPM {α : Type*} [MeasurableSpace α] (a : α) : ProbabilityMeasure α :=
  ⟨Measure.dirac a, inferInstance⟩

/-- **Fubini multilinearity, convexity, and weak continuity of independent mixed payoffs (`17.05`,
[maitra1996], [shapley1953]).** For any player `i`, bounded measurable continuation value `v`, state
`s`, and independent mixed profile `μ : ∀ j, ProbabilityMeasure (A j)`:
1. Replacing player `i`'s marginal by `ν` equals the `ν`-integral of the pure-action payoff map
   `a_i ↦ G.mixedPlayerPayoff i v s (Function.update μ i (diracPM a_i))`.
2. `G.mixedPlayerPayoff i v s (Function.update μ i ·)` is exact affine under `probMix`.
3. `G.mixedPlayerPayoff i v s` is jointly continuous in the product weak topology.
This differs from [shapley1953] by holding on arbitrary measurable state spaces and compact metric
Borel action spaces with individual player discounts. -/
@[main_result, cite maitra1996 "Chapter 4, multilinear independent mixed payoffs"
  (relation := adapted)]
theorem independent_mixed_payoff_multilinear_and_convex
    (i : ι) (v : BoundedMeasurable S) (s : S) (μ : ∀ j, ProbabilityMeasure (A j)) :
    (∀ ν : ProbabilityMeasure (A i),
      G.mixedPlayerPayoff i v s (Function.update μ i ν) =
        ∫ ai, G.mixedPlayerPayoff i v s
          (Function.update μ i (diracPM ai)) ∂(ν : Measure (A i))) ∧
    (∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ν₁ ν₂ : ProbabilityMeasure (A i)),
      G.mixedPlayerPayoff i v s (Function.update μ i (probMix t ht0 ht1 ν₁ ν₂)) =
        t * G.mixedPlayerPayoff i v s (Function.update μ i ν₁) +
        (1 - t) * G.mixedPlayerPayoff i v s (Function.update μ i ν₂)) ∧
    Continuous (G.mixedPlayerPayoff i v s) := by
  have hm_upd : Measurable (fun p : A i × (∀ j, A j) ↦ Function.update p.2 i p.1) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases h : j = i
      · subst h; simp only [Function.update_self]; exact measurable_fst
      · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_snd
  have hfub (ν : ProbabilityMeasure (A i)) :
      G.mixedPlayerPayoff i v s (Function.update μ i ν) =
        ∫ ai, G.mixedPlayerPayoff i v s
          (Function.update μ i (diracPM ai)) ∂(ν : Measure (A i)) := by
    have hfun : (fun j ↦ ((Function.update μ i ν j : ProbabilityMeasure (A j)) : Measure (A j))) =
        Function.update (fun j ↦ (μ j : Measure (A j))) i (ν : Measure (A i)) := by
      funext j
      by_cases h : j = i
      · subst h; simp only [Function.update_self]
      · simp only [Function.update_of_ne h]
    change ∫ a, (G.playerMDP i).actionValue v s a
        ∂Measure.pi (fun j ↦ (Function.update μ i ν j : Measure (A j))) = _
    rw [hfun, measure_pi_update_eq_map_prod (fun j ↦ (μ j : Measure (A j))) i (ν : Measure (A i)),
      integral_map (f := fun a : ∀ j, A j ↦ (G.playerMDP i).actionValue v s a)
        hm_upd.aemeasurable (G.stagePayoffCont i v s).continuous.measurable.aestronglyMeasurable]
    have hint : Integrable (fun p : A i × (∀ j, A j) ↦
        (G.playerMDP i).actionValue v s (Function.update p.2 i p.1))
        ((ν : Measure (A i)).prod (Measure.pi fun j ↦ (μ j : Measure (A j)))) :=
      ((G.stagePayoffCont i v s).continuous.comp (continuous_pi fun j ↦ by
        by_cases h : j = i
        · subst h; simpa only [Function.update_self] using continuous_fst
        · simp only [Function.update_of_ne h]
          exact (continuous_apply j).comp continuous_snd)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
    rw [integral_prod _ hint]
    refine integral_congr_ae (ae_of_all _ fun ai ↦ ?_)
    have hdir : (fun j ↦ ((Function.update μ i (diracPM ai) j :
          ProbabilityMeasure (A j)) : Measure (A j))) =
        Function.update (fun j ↦ (μ j : Measure (A j))) i (Measure.dirac ai) := by
      funext j
      by_cases h : j = i
      · subst h; rw [Function.update_self, Function.update_self]; rfl
      · rw [Function.update_of_ne h, Function.update_of_ne h]
    change _ = ∫ a, (G.playerMDP i).actionValue v s a
      ∂Measure.pi (fun j ↦ ((Function.update μ i (diracPM ai) j :
          ProbabilityMeasure (A j)) : Measure (A j)))
    rw [hdir, measure_pi_update_eq_map_prod (fun j ↦ (μ j : Measure (A j))) i (Measure.dirac ai),
      integral_map (f := fun a : ∀ j, A j ↦ (G.playerMDP i).actionValue v s a)
        hm_upd.aemeasurable (G.stagePayoffCont i v s).continuous.measurable.aestronglyMeasurable]
    have hint_d : Integrable (fun p : A i × (∀ j, A j) ↦
        (G.playerMDP i).actionValue v s (Function.update p.2 i p.1))
        ((Measure.dirac ai).prod (Measure.pi fun j ↦ (μ j : Measure (A j)))) :=
      ((G.stagePayoffCont i v s).continuous.comp (continuous_pi fun j ↦ by
        by_cases h : j = i
        · subst h; simpa only [Function.update_self] using continuous_fst
        · simp only [Function.update_of_ne h]
          exact (continuous_apply j).comp continuous_snd)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
    rw [integral_prod _ hint_d, integral_dirac]
  refine ⟨hfub, ?_, G.joint_mixed_payoff_continuous i v s⟩
  intro t ht0 ht1 ν₁ ν₂
  rw [hfub (probMix t ht0 ht1 ν₁ ν₂), hfub ν₁, hfub ν₂]
  have hcont_dirac : Continuous (diracPM : A i → ProbabilityMeasure (A i)) := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    change Tendsto (fun x : A i ↦ ∫ ω, f ω ∂(Measure.dirac x)) (𝓝 a)
      (𝓝 (∫ ω, f ω ∂(Measure.dirac a)))
    simp_rw [integral_dirac]
    exact f.continuous.continuousAt
  have hcont_i : Continuous (fun ai : A i ↦
      G.mixedPlayerPayoff i v s (Function.update μ i (diracPM ai))) := by
    refine (G.joint_mixed_payoff_continuous i v s).comp (continuous_pi fun j ↦ ?_)
    by_cases h : j = i
    · subst h
      have heq : (fun a : A j ↦ Function.update μ j (diracPM a) j) = diracPM :=
        funext fun a ↦ Function.update_self j (diracPM a) μ
      rw [heq]; exact hcont_dirac
    · have heq : (fun a : A i ↦ Function.update μ i (diracPM a) j) = fun _ ↦ μ j :=
        funext fun a ↦ Function.update_of_ne h (diracPM a) μ
      rw [heq]; exact continuous_const
  exact integral_probMix t ht0 ht1 ν₁ ν₂
    (hcont_i.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcont_i.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- **Marginal disintegration and stage-cost representation for independent full-history profiles
(`17.05`, [maitra1996]).** For any player-indexed full-history behavioral profile
`π : HistoryProfile ι S A`, initial probability measure `μ₀`, player `i`, and stage `n`:
1. The stage-`(n + 1)` joint marginal disintegrates through the independent product kernel
   `kernelPi (π.continuation n)`.
2. Player `i`'s stage-`0` expected cost equals the iterated integral over `μ₀` and the independent
   product measure `Measure.pi fun j ↦ π.initial j s`.
3. Under a stationary profile `κ`, stage-`n` joint marginal equals
   `stateMarginal ⊗ₘ kernelPi κ.kernel`, and player `i`'s stage-`n` expected cost equals
   `∫ s, (∫ a, G.cost i s a ∂Measure.pi fun j ↦ κ.kernel j s) ∂stateMarginal`.
This differs from [maitra1996] by proving the exact disintegration directly for the Ionescu–Tulcea
product path measure on arbitrary measurable state spaces and compact metric Borel action spaces. -/
@[main_result, cite maitra1996 "Chapter 4, independent history profile marginal disintegration"
  (relation := adapted)]
theorem independent_history_marginal_disintegration
    (π : HistoryProfile ι S A) (κ : StationaryProfile ι S A)
    (i : ι) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (n : ℕ) :
    let M := G.playerMDP i
    (M.jointMarginal (jointHistoryPolicy π) μ₀ (n + 1) =
      (((M.stateActionTrajectoryMeasure (jointHistoryPolicy π) μ₀).map (frestrictLe n)) ⊗ₘ
        (G.transition.comap
          (fun h : ControlledMarkovProcess.StateActionHistory (S := S) (A := ∀ j, A j) n ↦
            h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
          (measurable_pi_apply (⟨n, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n))) ⊗ₘ
        kernelPi (π.continuation n)).map fun x ↦ (x.1.2, x.2)) ∧
    (M.stageCost (jointHistoryPolicy π) μ₀ 0 =
      ∫ s, (∫ a, G.cost i s a ∂Measure.pi fun j ↦ π.initial j s) ∂μ₀) ∧
    (M.stageCost (jointHistoryPolicy (stationaryHistoryProfile κ)) μ₀ n =
      ∫ s, (∫ a, G.cost i s a ∂Measure.pi fun j ↦ κ.kernel j s)
        ∂M.stateMarginal (jointHistoryPolicy (stationaryHistoryProfile κ)) μ₀ n) := by
  intro M
  have : Nonempty ι := ⟨i⟩
  refine ⟨(G.trajectory_marginal_transition_identity π μ₀ n).2, ?_, ?_⟩
  · rw [M.stageCost_eq_integral_jointMarginal, M.jointMarginal_zero,
      ControlledMarkovProcess.initialStateActionLaw]
    have hci : Integrable (fun p : S × (∀ j, A j) ↦ G.cost i p.1 p.2)
        (μ₀ ⊗ₘ (jointHistoryPolicy π).initial) :=
      Integrable.of_bound (G.measurable_cost i).aestronglyMeasurable M.costBound
        (Eventually.of_forall fun p ↦
          Real.norm_eq_abs _ ▸ M.abs_cost_le_costBound p.1 p.2)
    change ∫ p : S × (∀ j, A j), G.cost i p.1 p.2 ∂(μ₀ ⊗ₘ (jointHistoryPolicy π).initial) = _
    rw [Measure.integral_compProd hci]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    change ∫ a, G.cost i s a ∂kernelPi π.initial s = _
    rw [kernelPi_apply]
  · let πs := jointHistoryPolicy (stationaryHistoryProfile κ)
    have hst : πs = GeneralMDP.stationaryPolicy (jointStationaryKernel κ) := by
      cases hπ : πs with | mk init cont =>
        have hi : init = jointStationaryKernel κ := by
          have := congrArg ControlledMarkovProcess.StateActionPolicy.initial hπ
          exact this.symm
        have hc : cont = fun _ ↦ (jointStationaryKernel κ).comap Prod.snd measurable_snd := by
          funext k; apply Kernel.ext; intro p
          have hk := congrArg (fun q ↦ q.continuation k p) hπ
          dsimp only at hk; rw [← hk]
          simp only [jointStationaryKernel, kernelPi_apply, Kernel.comap_apply]; rfl
        rw [hi, hc]; rfl
    have hcongr : ∀ (p₁ p₂ : ControlledMarkovProcess.StateActionPolicy)
        [IsMarkovKernel p₁.initial] [∀ k, IsMarkovKernel (p₁.continuation k)]
        [IsMarkovKernel p₂.initial] [∀ k, IsMarkovKernel (p₂.continuation k)],
        p₁ = p₂ →
          M.jointMarginal p₁ μ₀ n = M.jointMarginal p₂ μ₀ n ∧
          M.stateMarginal p₁ μ₀ n = M.stateMarginal p₂ μ₀ n := by
      rintro _ _ _ _ _ _ rfl; exact ⟨rfl, rfl⟩
    obtain ⟨hj, hs⟩ := hcongr πs (GeneralMDP.stationaryPolicy (jointStationaryKernel κ)) hst
    have hjm : M.jointMarginal πs μ₀ n = M.stateMarginal πs μ₀ n ⊗ₘ jointStationaryKernel κ := by
      rw [hj, hs]
      exact M.jointMarginal_stationary_eq_compProd (μ := μ₀) (jointStationaryKernel κ) n
    rw [M.stageCost_eq_integral_jointMarginal, hjm]
    have hci : Integrable (fun p : S × (∀ j, A j) ↦ G.cost i p.1 p.2)
        (M.stateMarginal πs μ₀ n ⊗ₘ jointStationaryKernel κ) :=
      Integrable.of_bound (G.measurable_cost i).aestronglyMeasurable M.costBound
        (Eventually.of_forall fun p ↦
          Real.norm_eq_abs _ ▸ M.abs_cost_le_costBound p.1 p.2)
    change ∫ p : S × (∀ j, A j), G.cost i p.1 p.2
        ∂(M.stateMarginal πs μ₀ n ⊗ₘ jointStationaryKernel κ) = _
    rw [Measure.integral_compProd hci]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    change ∫ a, G.cost i s a ∂kernelPi κ.kernel s = _
    rw [kernelPi_apply]

end IndependentPolicies

/-! ### Part 2: Correlated joint policies & dynamic correlated equilibria (`17.06`) -/

section CorrelatedPolicies

/-- Correlated stationary Markov joint-action policy: an arbitrary Markov kernel from states `S`
to joint action profiles `∀ i, A i` (`17.06`). -/
structure CorrelatedStationaryPolicy (ι S : Type*) (A : ι → Type*) [MeasurableSpace S]
    [∀ i, MeasurableSpace (A i)] where
  /-- Joint action distribution given current state `s`. -/
  kernel : Kernel S (∀ i, A i)
  /-- `kernel` is a Markov kernel. -/
  isMarkov : IsMarkovKernel kernel := by infer_instance

attribute [instance] CorrelatedStationaryPolicy.isMarkov

/-- Embed an independent stationary profile into correlated stationary policies via `kernelPi`. -/
noncomputable def CorrelatedStationaryPolicy.ofStationary
    (κ : StationaryProfile ι S A) : CorrelatedStationaryPolicy ι S A :=
  ⟨jointStationaryKernel κ, inferInstance⟩

/-- Correlated full-history joint-action policy: an arbitrary joint `StateActionPolicy` over
`∀ i, A i` (`17.06`). -/
structure CorrelatedHistoryPolicy (ι S : Type*) (A : ι → Type*) [MeasurableSpace S]
    [∀ i, MeasurableSpace (A i)] where
  /-- Underlying joint-action full-history policy. -/
  toPolicy : ControlledMarkovProcess.StateActionPolicy (S := S) (A := ∀ i, A i)
  /-- Initial joint kernel is Markov. -/
  isMarkov_initial : IsMarkovKernel toPolicy.initial := by infer_instance
  /-- Every continuation joint kernel is Markov. -/
  isMarkov_continuation : ∀ n, IsMarkovKernel (toPolicy.continuation n) := by infer_instance

attribute [instance] CorrelatedHistoryPolicy.isMarkov_initial
attribute [instance] CorrelatedHistoryPolicy.isMarkov_continuation

/-- Embed an independent full-history profile into correlated full-history policies. -/
noncomputable def CorrelatedHistoryPolicy.ofHistoryProfile
    (π : HistoryProfile ι S A) : CorrelatedHistoryPolicy ι S A :=
  ⟨jointHistoryPolicy π, inferInstance, inferInstance⟩

/-- Embed a correlated stationary Markov policy as a correlated full-history policy. -/
noncomputable def CorrelatedHistoryPolicy.ofCorrelatedStationary
    (γ : CorrelatedStationaryPolicy ι S A) : CorrelatedHistoryPolicy ι S A :=
  ⟨GeneralMDP.stationaryPolicy γ.kernel, inferInstance, inferInstance⟩

variable (G : GeneralMarkovGame ι S A)

/-- Player `i`'s Bellman evaluation operator under an arbitrary correlated stationary policy `γ`. -/
noncomputable def correlatedPlayerEvalOperator (γ : CorrelatedStationaryPolicy ι S A) (i : ι)
    (v : BoundedMeasurable S) : BoundedMeasurable S where
  toFun s := ∫ a, (G.playerMDP i).actionValue v s a ∂γ.kernel s
  measurable_toFun := by
    have hm_int : Measurable (fun p : S × (∀ j, A j) ↦ ∫ s', v s' ∂G.transition p) :=
      ((v.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × (∀ j, A j)))).integral_kernel_prod_right'
          (κ := G.transition)).measurable
    have hq_meas : Measurable (Function.uncurry fun s a ↦ (G.playerMDP i).actionValue v s a) :=
      (G.measurable_cost i).add (hm_int.const_mul _)
    exact (hq_meas.stronglyMeasurable.integral_kernel_prod_right' (κ := γ.kernel)).measurable
  exists_bound := by
    refine ⟨(G.playerMDP i).costBound + G.discount i * ‖v‖, fun s ↦ ?_⟩
    have hq_int : Integrable (fun a ↦ (G.playerMDP i).actionValue v s a) (γ.kernel s) :=
      (G.stagePayoffCont i v s).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc |∫ a, (G.playerMDP i).actionValue v s a ∂γ.kernel s|
        = ‖∫ a, (G.playerMDP i).actionValue v s a ∂γ.kernel s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ a, ‖(G.playerMDP i).actionValue v s a‖ ∂γ.kernel s :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, ((G.playerMDP i).costBound + G.discount i * ‖v‖) ∂γ.kernel s :=
          integral_mono hq_int.norm (integrable_const _) fun a ↦
            (G.playerMDP i).abs_actionValue_le v s a
      _ = (G.playerMDP i).costBound + G.discount i * ‖v‖ := by simp

/-- Strict `(G.discount i)`-contraction of `correlatedPlayerEvalOperator`. -/
theorem correlated_eval_operator_contracting (γ : CorrelatedStationaryPolicy ι S A) (i : ι) :
    ContractingWith (G.discount i) (G.correlatedPlayerEvalOperator γ i) := by
  refine ⟨G.discount_lt_one i, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm (a := v) (b := w),
    BoundedMeasurable.dist_le_iff (mul_nonneg (G.discount i).coe_nonneg (norm_nonneg (v - w)))]
  intro s
  have hv : Integrable (fun a ↦ (G.playerMDP i).actionValue v s a) (γ.kernel s) :=
    (G.stagePayoffCont i v s).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hw : Integrable (fun a ↦ (G.playerMDP i).actionValue w s a) (γ.kernel s) :=
    (G.stagePayoffCont i w s).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc |(G.correlatedPlayerEvalOperator γ i v) s - (G.correlatedPlayerEvalOperator γ i w) s|
      = |∫ a, ((G.playerMDP i).actionValue v s a - (G.playerMDP i).actionValue w s a)
          ∂γ.kernel s| := by
        change |(∫ a, (G.playerMDP i).actionValue v s a ∂γ.kernel s) -
          (∫ a, (G.playerMDP i).actionValue w s a ∂γ.kernel s)| = _
        rw [← integral_sub hv hw]
    _ = ‖∫ a, ((G.playerMDP i).actionValue v s a - (G.playerMDP i).actionValue w s a)
          ∂γ.kernel s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ a, ‖(G.playerMDP i).actionValue v s a - (G.playerMDP i).actionValue w s a‖
          ∂γ.kernel s := norm_integral_le_integral_norm _
    _ ≤ ∫ _, ((G.discount i : ℝ) * ‖v - w‖) ∂γ.kernel s :=
        integral_mono (hv.sub hw).norm (integrable_const _) fun a ↦ by
          rw [Real.norm_eq_abs]
          exact (G.playerMDP i).abs_actionValue_sub_le v w s a
    _ = (G.discount i : ℝ) * ‖v - w‖ := by simp

/-- Unique bounded measurable Bellman evaluation value of player `i` under correlated stationary
policy `γ`. -/
noncomputable def correlatedStationaryValue (γ : CorrelatedStationaryPolicy ι S A) (i : ι) :
    BoundedMeasurable S :=
  (G.correlated_eval_operator_contracting γ i).fixedPoint (G.correlatedPlayerEvalOperator γ i)

theorem correlatedStationaryValue_fixed (γ : CorrelatedStationaryPolicy ι S A) (i : ι) :
    G.correlatedPlayerEvalOperator γ i (G.correlatedStationaryValue γ i) =
      G.correlatedStationaryValue γ i :=
  (G.correlated_eval_operator_contracting γ i).fixedPoint_isFixedPt

theorem correlatedStationaryValue_unique (γ : CorrelatedStationaryPolicy ι S A) (i : ι)
    {v : BoundedMeasurable S} (hv : G.correlatedPlayerEvalOperator γ i v = v) :
    v = G.correlatedStationaryValue γ i :=
  (G.correlated_eval_operator_contracting γ i).fixedPoint_unique hv

lemma correlatedStationaryValue_ofStationary (κ : StationaryProfile ι S A) (i : ι) :
    G.correlatedStationaryValue (CorrelatedStationaryPolicy.ofStationary κ) i =
      G.stationaryValue κ i :=
  (G.correlatedStationaryValue_unique (CorrelatedStationaryPolicy.ofStationary κ) i
    (G.stationaryValue_fixed κ i)).symm

/-- Player `i`'s actual Ionescu–Tulcea expected discounted return under a correlated full-history
policy `π` and initial distribution `μ₀`. -/
noncomputable def correlatedPlayerReturn (π : CorrelatedHistoryPolicy ι S A) (i : ι)
    (μ₀ : Measure S) : ℝ :=
  (G.playerMDP i).discountedReturn π.toPolicy μ₀

lemma correlatedPlayerReturn_ofHistoryProfile (π : HistoryProfile ι S A) (i : ι)
    (μ₀ : Measure S) :
    G.correlatedPlayerReturn (CorrelatedHistoryPolicy.ofHistoryProfile π) i μ₀ =
      G.playerReturn π i μ₀ := rfl

/-- **Correlated stationary policy evaluation equals the unique Bellman fixed point (`17.06`,
[aumann1974], [maitra1996]).** For every correlated stationary Markov joint-action policy `γ`,
player `i`, and initial probability measure `μ₀`, player `i`'s actual Ionescu–Tulcea expected
discounted return equals `∫ s, G.correlatedStationaryValue γ i s ∂μ₀`, and
`G.correlatedStationaryValue γ i` is the unique fixed point of `correlatedPlayerEvalOperator γ i`.
This differs from [aumann1974] by evaluating correlated Markov recommendations over infinite-horizon
stochastic trajectories on arbitrary measurable state spaces and compact metric Borel action
spaces. -/
@[main_result, cite aumann1974 "Section 2, correlated strategy evaluation" (relation := adapted)]
theorem correlated_stationary_eval_eq_return
    (γ : CorrelatedStationaryPolicy ι S A) (i : ι) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    G.correlatedPlayerReturn (CorrelatedHistoryPolicy.ofCorrelatedStationary γ) i μ₀ =
      ∫ s, G.correlatedStationaryValue γ i s ∂μ₀ := by
  let π := GeneralMDP.stationaryPolicy γ.kernel
  let M := G.playerMDP i
  let v := G.correlatedStationaryValue γ i
  have hm_int : Measurable (fun p : S × (∀ j, A j) ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × (∀ j, A j)))).integral_kernel_prod_right'
        (κ := M.transition)).measurable
  have hq_meas : Measurable (Function.uncurry fun s a ↦ M.actionValue v s a) :=
    M.measurable_cost.add (hm_int.const_mul _)
  have hstep (n : ℕ) :
      M.stageCost π μ₀ n +
          M.discount * ∫ ω, v (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ := by
    have hq_int : Integrable (fun ω : ℕ → S × (∀ j, A j) ↦ ∫ s', v s' ∂M.transition (ω n))
        (M.stateActionTrajectoryMeasure π μ₀) :=
      Integrable.of_bound (hm_int.comp (measurable_pi_apply n)).aestronglyMeasurable ‖v‖
        (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using v.abs_integral_le_norm (M.transition (ω n)))
    have hsum : M.stageCost π μ₀ n +
        M.discount * ∫ ω, v (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ p : S × (∀ j, A j), M.actionValue v p.1 p.2 ∂M.jointMarginal π μ₀ n := by
      rw [M.integral_nextState_trajectoryMeasure π μ₀ v n, ← integral_const_mul]
      dsimp only [GeneralMDP.stageCost]
      rw [← integral_add (M.integrable_stageCost π μ₀ n) (hq_int.const_mul _)]
      unfold GeneralMDP.jointMarginal
      exact (integral_map (φ := fun ω : ℕ → S × (∀ j, A j) ↦ ω n)
        (f := Function.uncurry fun s a ↦ M.actionValue v s a)
        (measurable_pi_apply n).aemeasurable hq_meas.aestronglyMeasurable).symm
    have hmap_v : ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ s, v s ∂M.stateMarginal π μ₀ n := by
      unfold GeneralMDP.stateMarginal
      exact (integral_map (φ := fun ω : ℕ → S × (∀ j, A j) ↦ (ω n).1)
        (measurable_fst.comp (measurable_pi_apply n)).aemeasurable
        v.stronglyMeasurable.aestronglyMeasurable).symm
    rw [hsum, hmap_v]
    have hQ_int : Integrable (Function.uncurry fun s a ↦ M.actionValue v s a)
        (M.jointMarginal π μ₀ n) :=
      Integrable.of_bound hq_meas.aestronglyMeasurable (M.costBound + M.discount * ‖v‖)
        (Eventually.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs, Function.uncurry] using M.abs_actionValue_le v p.1 p.2)
    have hjm : M.jointMarginal π μ₀ n = M.stateMarginal π μ₀ n ⊗ₘ γ.kernel :=
      M.jointMarginal_stationary_eq_compProd (μ := μ₀) γ.kernel n
    rw [hjm]
    have hQ_cp : Integrable (fun p : S × (∀ j, A j) ↦ M.actionValue v p.1 p.2)
        (M.stateMarginal π μ₀ n ⊗ₘ γ.kernel) := by rwa [← hjm]
    rw [Measure.integral_compProd hQ_cp]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    exact congrFun (congrArg DFunLike.coe (G.correlatedStationaryValue_fixed γ i)) s
  have htele (N : ℕ) :
      ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * M.stageCost π μ₀ n =
        ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ -
          (M.discount : ℝ) ^ N * ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀ := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hn := congrArg ((M.discount : ℝ) ^ N * ·) (hstep N)
      rw [Finset.sum_range_succ, pow_succ]; linarith
  have h0 : ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ = ∫ s, v s ∂μ₀ := by
    conv_rhs => rw [← M.stateMarginal_zero π μ₀]
    unfold GeneralMDP.stateMarginal
    exact (integral_map (φ := fun ω : ℕ → S × (∀ j, A j) ↦ (ω 0).1)
      (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
      v.stronglyMeasurable.aestronglyMeasurable).symm
  have hrem : Tendsto (fun N : ℕ ↦ (M.discount : ℝ) ^ N *
      ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_)
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
          M.discount_lt_one_real).mul_const ‖v‖)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg N)]
    have hbd : |∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀| ≤ ‖v‖ := by
      calc |∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀|
          = |∫ s, v s ∂M.stateMarginal π μ₀ N| := by
            unfold GeneralMDP.stateMarginal
            rw [integral_map (φ := fun ω : ℕ → S × (∀ j, A j) ↦ (ω N).1)
              (measurable_fst.comp (measurable_pi_apply N)).aemeasurable
              v.stronglyMeasurable.aestronglyMeasurable]
        _ ≤ ‖v‖ := v.abs_integral_le_norm _
    exact mul_le_mul_of_nonneg_left hbd (pow_nonneg M.discount_nonneg N)
  have hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      (M.discount : ℝ) ^ n * M.stageCost π μ₀ n) atTop (𝓝 (∫ s, v s ∂μ₀)) := by
    have ht : Tendsto (fun N : ℕ ↦
        ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ -
          (M.discount : ℝ) ^ N * ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀)
        atTop (𝓝 (∫ s, v s ∂μ₀ - 0)) := by
      rw [h0]; exact tendsto_const_nhds.sub hrem
    simpa only [sub_zero, htele] using ht
  exact tendsto_nhds_unique (M.summable_discounted_stageCost π μ₀).hasSum.tendsto_sum_nat hlim

/-- **Admissible Markov correlated equilibrium (`17.06`).** A correlated stationary policy `γ` is
supported on the joint admissible sets and satisfies Bellman obedience against every measurable
recommendation-contingent deviation rule `δ : S → A i → A i` taking values in `G.admissible i s`.
-/
def IsMarkovCorrelatedEquilibrium (γ : CorrelatedStationaryPolicy ι S A) : Prop :=
  (∀ s, γ.kernel s (Set.univ.pi fun j ↦ G.admissible j s) = 1) ∧
  (∀ (i : ι) (s : S) (δ : A i → A i), Measurable δ →
    (∀ ai, δ ai ∈ G.admissible i s) →
    ∫ a, (G.playerMDP i).actionValue (G.correlatedStationaryValue γ i) s a ∂γ.kernel s ≤
      ∫ a, (G.playerMDP i).actionValue (G.correlatedStationaryValue γ i) s
        (Function.update a i (δ (a i))) ∂γ.kernel s)

/-- **Admissible Markov coarse-correlated equilibrium (`17.06`).** A correlated stationary policy
`γ` is supported on the joint admissible sets and satisfies Bellman obedience against every
unconditional admissible action deviation `a' ∈ G.admissible i s` (equivalently, every randomized
deviation kernel supported on `G.admissible i s`). -/
def IsMarkovCoarseCorrelatedEquilibrium (γ : CorrelatedStationaryPolicy ι S A) : Prop :=
  (∀ s, γ.kernel s (Set.univ.pi fun j ↦ G.admissible j s) = 1) ∧
  (∀ (i : ι) (s : S) (a' : A i), a' ∈ G.admissible i s →
    ∫ a, (G.playerMDP i).actionValue (G.correlatedStationaryValue γ i) s a ∂γ.kernel s ≤
      ∫ a, (G.playerMDP i).actionValue (G.correlatedStationaryValue γ i) s
        (Function.update a i a') ∂γ.kernel s)

/-- **Markov correlated equilibrium implies Markov coarse-correlated equilibrium and blocks all
randomized unconditional stationary deviations (`17.06`, [aumann1974]).** Constant deviations are
measurable recommendation-contingent rules, and integrating over any admissible Markov deviation
kernel `σ : Kernel S (A i)` preserves the Bellman obedience inequality. This differs from
[aumann1974] by establishing the implication for dynamic infinite-horizon Bellman values on
arbitrary measurable state spaces and compact metric Borel action spaces. -/
@[main_result, cite aumann1974 "Section 2, correlated implies coarse-correlated equilibrium"
  (relation := adapted)]
theorem markov_correlated_eq_implies_coarse_correlated_eq
    (γ : CorrelatedStationaryPolicy ι S A) (hce : G.IsMarkovCorrelatedEquilibrium γ) :
    G.IsMarkovCoarseCorrelatedEquilibrium γ ∧
    (∀ (i : ι) (s : S) (σ : Kernel S (A i)) [IsMarkovKernel σ],
      σ s (G.admissible i s) = 1 →
      ∫ a, (G.playerMDP i).actionValue (G.correlatedStationaryValue γ i) s a ∂γ.kernel s ≤
        ∫ ai, (∫ a, (G.playerMDP i).actionValue (G.correlatedStationaryValue γ i) s
          (Function.update a i ai) ∂γ.kernel s) ∂σ s) := by
  have hcce : G.IsMarkovCoarseCorrelatedEquilibrium γ :=
    ⟨hce.1, fun i s a' ha' ↦ hce.2 i s (fun _ ↦ a') measurable_const (fun _ ↦ ha')⟩
  refine ⟨hcce, fun i s σ _ hσ ↦ ?_⟩
  let v := G.correlatedStationaryValue γ i
  have hm_adm : MeasurableSet (G.admissible i s) :=
    (G.isCompact_admissible i s).isClosed.measurableSet
  have hae_mem : ∀ᵐ ai ∂σ s, ai ∈ G.admissible i s :=
    ae_iff.mpr (by
      change σ s (G.admissible i s)ᶜ = 0
      rw [measure_compl hm_adm (measure_ne_top _ _), hσ, measure_univ, tsub_self])
  have hcont_f : Continuous (fun ai : A i ↦
      ∫ a, (G.playerMDP i).actionValue v s (Function.update a i ai) ∂γ.kernel s) := by
    refine continuous_of_dominated (bound := fun _ ↦ (G.playerMDP i).costBound + G.discount i * ‖v‖)
      (fun ai ↦ ((G.stagePayoffCont i v s).continuous.comp (continuous_pi fun j ↦ by
        by_cases h : j = i
        · subst h; simpa only [Function.update_self] using continuous_const
        · simpa only [Function.update_of_ne h] using continuous_apply j)).aestronglyMeasurable)
      (fun ai ↦ ae_of_all _ fun a ↦
        Real.norm_eq_abs _ ▸ (G.playerMDP i).abs_actionValue_le v s _)
      (integrable_const _)
      (ae_of_all _ fun a ↦ (G.stagePayoffCont i v s).continuous.comp (continuous_pi fun j ↦ by
        by_cases h : j = i
        · subst h; simpa only [Function.update_self] using (continuous_id' : Continuous fun x ↦ x)
        · simpa only [Function.update_of_ne h] using continuous_const))
  calc ∫ a, (G.playerMDP i).actionValue v s a ∂γ.kernel s
      = ∫ _, (∫ a, (G.playerMDP i).actionValue v s a ∂γ.kernel s) ∂σ s := by simp
    _ ≤ ∫ ai, (∫ a, (G.playerMDP i).actionValue v s (Function.update a i ai) ∂γ.kernel s)
          ∂σ s :=
        integral_mono_ae (integrable_const _)
          (hcont_f.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hae_mem.mono fun ai hai ↦ hcce.2 i s ai hai)

/-- **Embedding of stationary Markov perfect equilibria into Markov correlated equilibria (`17.06`,
[aumann1974], [shapley1953]).** Every admissible stationary Markov perfect equilibrium `κ` embeds
via `CorrelatedStationaryPolicy.ofStationary κ` into a Markov correlated equilibrium (hence also a
Markov coarse-correlated equilibrium) with identical player values and identical discounted returns
for every initial probability measure `μ₀`. This differs from [aumann1974] by holding for
infinite-horizon stochastic games on arbitrary measurable state spaces and compact metric Borel
action spaces with individual discounts. -/
@[main_result, cite aumann1974 "Section 2, Nash equilibria embed as correlated equilibria"
  (relation := adapted)]
theorem markov_perfect_embed_correlated_eq
    (κ : StationaryProfile ι S A) (hadm : ∀ i s, κ.kernel i s (G.admissible i s) = 1)
    (hmpe : ∀ i : ι, G.stationaryValue κ i =
      (G.bestResponseMDP κ i).optimalValueBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i)) :
    let γ := CorrelatedStationaryPolicy.ofStationary κ
    G.IsMarkovCorrelatedEquilibrium γ ∧
    G.IsMarkovCoarseCorrelatedEquilibrium γ ∧
    (∀ i, G.correlatedStationaryValue γ i = G.stationaryValue κ i) ∧
    (∀ (i : ι) (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
      G.correlatedPlayerReturn (CorrelatedHistoryPolicy.ofCorrelatedStationary γ) i μ₀ =
        G.playerReturn (stationaryHistoryProfile κ) i μ₀) := by
  intro γ
  have hval : ∀ i, G.correlatedStationaryValue γ i = G.stationaryValue κ i := fun i ↦
    G.correlatedStationaryValue_ofStationary κ i
  have hsupp : ∀ s, γ.kernel s (Set.univ.pi fun j ↦ G.admissible j s) = 1 := fun s ↦ by
    change Measure.pi (fun j ↦ κ.kernel j s) (Set.univ.pi fun j ↦ G.admissible j s) = 1
    rw [Measure.pi_pi]
    exact Finset.prod_eq_one fun j _ ↦ hadm j s
  have hce : G.IsMarkovCorrelatedEquilibrium γ := by
    refine ⟨hsupp, fun i s δ hδ hmem ↦ ?_⟩
    rw [hval i]
    let v := G.stationaryValue κ i
    have hv_fix : ∀ a' ∈ G.admissible i s,
        v s ≤ (G.bestResponseMDP κ i).actionValue v s a' := fun a' ha' ↦ by
      have hbm : v = (G.bestResponseMDP κ i).optimalValueBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i) := hmpe i
      have hopt : (G.bestResponseMDP κ i).bellmanFun v s = v s := by
        rw [hbm]
        exact congrArg (fun g : BoundedMeasurable S ↦ g s)
          ((G.bestResponseMDP κ i).optimalValueBM_fixed
            (G.continuous_bestResponseMDP_cost_right κ i)
            (G.setwiseContinuous_bestResponseMDP κ i))
      rw [← hopt]
      exact csInf_le (((G.bestResponseMDP κ i).isCompact_admissible s).image_of_continuousOn
        ((G.bestResponseMDP κ i).continuous_actionValue_right
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i) v s).continuousOn).bddBelow
        ⟨a', ha', rfl⟩
    have hsplit_lhs : ∫ a, (G.playerMDP i).actionValue v s a ∂γ.kernel s = v s :=
      congrFun (congrArg DFunLike.coe (G.stationaryValue_fixed κ i)) s
    rw [hsplit_lhs]
    -- Disintegrate `Measure.pi (fun j ↦ κ.kernel j s)` into `(κ.kernel i s) × (Measure.pi κ s)`
    have hm_upd : Measurable (fun p : A i × (∀ j, A j) ↦ Function.update p.2 i p.1) :=
      measurable_pi_iff.mpr fun j ↦ by
        by_cases h : j = i
        · subst h; simp only [Function.update_self]; exact measurable_fst
        · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_snd
    have hpi : γ.kernel s =
        ((κ.kernel i s).prod (γ.kernel s)).map (fun p ↦ Function.update p.2 i p.1) := by
      have h := measure_pi_update_eq_map_prod (fun j ↦ κ.kernel j s) i (κ.kernel i s)
      rw [Function.update_eq_self] at h
      exact h
    have hm_dev : Measurable (fun a : ∀ j, A j ↦
        (G.playerMDP i).actionValue v s (Function.update a i (δ (a i)))) :=
      (G.stagePayoffCont i v s).continuous.measurable.comp
        (measurable_pi_iff.mpr fun j ↦ by
          by_cases h : j = i
          · subst h; simp only [Function.update_self]
            exact hδ.comp (measurable_pi_apply j)
          · simp only [Function.update_of_ne h]; exact measurable_pi_apply j)
    rw [hpi, integral_map hm_upd.aemeasurable hm_dev.aestronglyMeasurable]
    have hint_dev : Integrable (fun p : A i × (∀ j, A j) ↦
        (G.playerMDP i).actionValue v s (Function.update p.2 i (δ p.1)))
        ((κ.kernel i s).prod (γ.kernel s)) :=
      Integrable.of_bound
        ((G.stagePayoffCont i v s).continuous.measurable.comp
          (measurable_pi_iff.mpr fun j ↦ by
            by_cases h : j = i
            · subst h; simp only [Function.update_self]; exact hδ.comp measurable_fst
            · simp only [Function.update_of_ne h]
              exact (measurable_pi_apply j).comp measurable_snd)).aestronglyMeasurable
        ((G.playerMDP i).costBound + G.discount i * ‖v‖)
        (Eventually.of_forall fun p ↦
          Real.norm_eq_abs _ ▸ (G.playerMDP i).abs_actionValue_le v s _)
    have hsimp : (fun p : A i × (∀ j, A j) ↦
        (G.playerMDP i).actionValue v s
          (Function.update (Function.update p.2 i p.1) i (δ (Function.update p.2 i p.1 i)))) =
        fun p ↦ (G.playerMDP i).actionValue v s (Function.update p.2 i (δ p.1)) := by
      funext p; simp only [Function.update_self, Function.update_idem]
    rw [hsimp, integral_prod _ hint_dev]
    calc v s = ∫ _, v s ∂κ.kernel i s := by simp
      _ ≤ ∫ ai, (∫ b, (G.playerMDP i).actionValue v s (Function.update b i (δ ai)) ∂γ.kernel s)
            ∂κ.kernel i s :=
          integral_mono (integrable_const _) hint_dev.integral_prod_left fun ai ↦ by
            have hdir := G.integral_player_action_value_deviate κ i
              (Kernel.deterministic (fun _ : S ↦ δ ai) measurable_const) v s
            rw [Kernel.deterministic_apply, integral_dirac] at hdir
            have hbr : ∫ b, (G.playerMDP i).actionValue v s (Function.update b i (δ ai))
                ∂γ.kernel s = (G.bestResponseMDP κ i).actionValue v s (δ ai) := by
              rw [← hdir, measure_pi_update_eq_map_prod (fun j ↦ κ.kernel j s) i
                (Measure.dirac (δ ai)),
                integral_map (f := fun a : ∀ j, A j ↦ (G.playerMDP i).actionValue v s a)
                  hm_upd.aemeasurable
                  (G.stagePayoffCont i v s).continuous.measurable.aestronglyMeasurable]
              have hint_d : Integrable (fun p : A i × (∀ j, A j) ↦
                  (G.playerMDP i).actionValue v s (Function.update p.2 i p.1))
                  ((Measure.dirac (δ ai)).prod (Measure.pi fun j ↦ κ.kernel j s)) :=
                ((G.stagePayoffCont i v s).continuous.comp (continuous_pi fun j ↦ by
                  by_cases h : j = i
                  · subst h; simpa only [Function.update_self] using continuous_fst
                  · simp only [Function.update_of_ne h]
                    exact (continuous_apply j).comp continuous_snd))
                  |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
              rw [integral_prod _ hint_d, integral_dirac]; rfl
            rw [hbr]; exact hv_fix (δ ai) (hmem ai)
  refine ⟨hce, (G.markov_correlated_eq_implies_coarse_correlated_eq γ hce).1, hval,
    fun i μ₀ _ ↦ ?_⟩
  rw [G.correlated_stationary_eval_eq_return γ i μ₀, hval i,
    G.stationary_profile_value_eq_bellman_fixed_point κ i μ₀]

/-- One-stage correlated equilibrium distributions at state `s` for continuation value vector `v`,
requiring closed-set admissible support and obedience against every continuous deviation map
`δ : A i → A i` valued in `G.admissible i s`. -/
def OneStageCE (v : ι → BoundedMeasurable S) (s : S) : Set (ProbabilityMeasure (∀ j, A j)) :=
  {μ | (μ : Measure (∀ j, A j)) (Set.univ.pi fun j ↦ G.admissible j s) = 1 ∧
    ∀ (i : ι) (δ : A i → A i), Continuous δ → (∀ ai, δ ai ∈ G.admissible i s) →
      ∫ a, (G.playerMDP i).actionValue (v i) s a ∂(μ : Measure (∀ j, A j)) ≤
        ∫ a, (G.playerMDP i).actionValue (v i) s
          (Function.update a i (δ (a i))) ∂(μ : Measure (∀ j, A j))}

/-- **Convexity and weak compactness of the one-stage correlated equilibrium polytope (`17.06`,
[aumann1974]).** At every state `s` and for every bounded measurable continuation value vector
`v : ι → BoundedMeasurable S`, `G.OneStageCE v s` is convex under `probMix` and weakly compact in
`ProbabilityMeasure (∀ j, A j)`. This differs from [aumann1974] by proving convexity and Prokhorov
weak compactness on arbitrary compact metric Borel product action spaces. -/
@[main_result, cite aumann1974 "Section 2, convexity and compactness of correlated equilibria"
  (relation := adapted)]
theorem one_stage_correlated_eq_convex_compact (v : ι → BoundedMeasurable S) (s : S) :
    (∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {μ₁ μ₂ : ProbabilityMeasure (∀ j, A j)},
      μ₁ ∈ G.OneStageCE v s → μ₂ ∈ G.OneStageCE v s →
        probMix t ht0 ht1 μ₁ μ₂ ∈ G.OneStageCE v s) ∧
    IsCompact (G.OneStageCE v s) := by
  let K : Set (∀ j, A j) := Set.univ.pi fun j ↦ G.admissible j s
  have hK_closed : IsClosed K := (G.isCompact_joint_admissible s).isClosed
  have hK_ne : K.Nonempty := ⟨fun j ↦ (G.nonempty_admissible j s).choose,
    fun j _ ↦ (G.nonempty_admissible j s).choose_spec⟩
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  -- Convexity under `probMix`
  have hconv : ∀ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {μ₁ μ₂ : ProbabilityMeasure (∀ j, A j)},
      μ₁ ∈ G.OneStageCE v s → μ₂ ∈ G.OneStageCE v s →
        probMix t ht0 ht1 μ₁ μ₂ ∈ G.OneStageCE v s := by
    intro t ht0 ht1 μ₁ μ₂ h1 h2
    refine ⟨?_, ?_⟩
    · rw [probMix_toMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
        smul_eq_mul, smul_eq_mul, h1.1, h2.1, mul_one, mul_one,
        ← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1)]
      simp
    · intro i δ hδ hmem
      have hql : Continuous (fun a : ∀ j, A j ↦ (G.playerMDP i).actionValue (v i) s a) :=
        (G.stagePayoffCont i (v i) s).continuous
      have hqr : Continuous (fun a : ∀ j, A j ↦
          (G.playerMDP i).actionValue (v i) s (Function.update a i (δ (a i)))) :=
        hql.comp (continuous_pi fun j ↦ by
          by_cases h : j = i
          · subst h; simp only [Function.update_self]; exact hδ.comp (continuous_apply j)
          · simp only [Function.update_of_ne h]; exact continuous_apply j)
      rw [integral_probMix t ht0 ht1 μ₁ μ₂
            (hql.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (hql.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
          integral_probMix t ht0 ht1 μ₁ μ₂
            (hqr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (hqr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      have h1i := mul_le_mul_of_nonneg_left (h1.2 i δ hδ hmem) ht0
      have h2i := mul_le_mul_of_nonneg_left (h2.2 i δ hδ hmem) (sub_nonneg.mpr ht1)
      linarith
  -- Support equivalence: `μ K = 1 ↔ ∫ x, infDist x K ∂μ = 0` for closed nonempty `K`
  have hsupp_iff (μ : ProbabilityMeasure (∀ j, A j)) :
      (μ : Measure (∀ j, A j)) K = 1 ↔
        ∫ x, Metric.infDist x K ∂(μ : Measure (∀ j, A j)) = 0 := by
    have hc_d : Continuous (fun x : ∀ j, A j ↦ Metric.infDist x K) :=
      Metric.continuous_infDist_pt K
    have hi_d : Integrable (fun x : ∀ j, A j ↦ Metric.infDist x K) (μ : Measure (∀ j, A j)) :=
      hc_d.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_eq_zero_iff_of_nonneg (fun x ↦ Metric.infDist_nonneg) hi_d]
    have hae_eq : (∀ᵐ x ∂(μ : Measure (∀ j, A j)), Metric.infDist x K = 0) ↔
        ∀ᵐ x ∂(μ : Measure (∀ j, A j)), x ∈ K :=
      Filter.eventually_congr (ae_of_all _ fun x ↦ hK_closed.mem_iff_infDist_zero hK_ne |>.symm)
    change (μ : Measure (∀ j, A j)) K = 1 ↔
      ∀ᵐ x ∂(μ : Measure (∀ j, A j)), Metric.infDist x K = 0
    rw [hae_eq, ae_iff]
    constructor
    · intro hK1
      change (μ : Measure (∀ j, A j)) Kᶜ = 0
      rw [measure_compl hK_meas (measure_ne_top _ _), hK1, measure_univ, tsub_self]
    · intro hc0
      have hadd := measure_add_measure_compl (μ := (μ : Measure (∀ j, A j))) hK_meas
      change (μ : Measure (∀ j, A j)) Kᶜ = 0 at hc0
      rw [hc0, add_zero, measure_univ] at hadd
      exact hadd
  -- Weak closedness of `G.OneStageCE v s`
  have hcont_int (f : C(∀ j, A j, ℝ)) :
      Continuous (fun μ : ProbabilityMeasure (∀ j, A j) ↦ ∫ x, f x ∂(μ : Measure (∀ j, A j))) := by
    let fb : BoundedContinuousFunction (∀ j, A j) ℝ := BoundedContinuousFunction.mkOfCompact f
    exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction fb
  have hclosed : IsClosed (G.OneStageCE v s) := by
    have hset : G.OneStageCE v s =
        {μ : ProbabilityMeasure (∀ j, A j) |
          ∫ x, Metric.infDist x K ∂(μ : Measure (∀ j, A j)) = 0} ∩
        ⋂ (i : ι) (δ : A i → A i) (_ : Continuous δ) (_ : ∀ ai, δ ai ∈ G.admissible i s),
          {μ : ProbabilityMeasure (∀ j, A j) |
            ∫ a, (G.playerMDP i).actionValue (v i) s a ∂(μ : Measure (∀ j, A j)) ≤
              ∫ a, (G.playerMDP i).actionValue (v i) s
                (Function.update a i (δ (a i))) ∂(μ : Measure (∀ j, A j))} := by
      ext μ
      simp only [OneStageCE, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact and_congr (hsupp_iff μ) Iff.rfl
    rw [hset]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_eq (hcont_int ⟨fun x ↦ Metric.infDist x K, Metric.continuous_infDist_pt K⟩)
        continuous_const
    · refine isClosed_iInter fun i ↦ isClosed_iInter fun δ ↦ isClosed_iInter fun hδ ↦
        isClosed_iInter fun _ ↦ ?_
      let hql : C(∀ j, A j, ℝ) := G.stagePayoffCont i (v i) s
      let hqr : C(∀ j, A j, ℝ) :=
        ⟨fun a ↦ (G.playerMDP i).actionValue (v i) s (Function.update a i (δ (a i))),
          (G.stagePayoffCont i (v i) s).continuous.comp (continuous_pi fun j ↦ by
            by_cases h : j = i
            · subst h; simp only [Function.update_self]; exact hδ.comp (continuous_apply j)
            · simp only [Function.update_of_ne h]; exact continuous_apply j)⟩
      exact isClosed_le (hcont_int hql) (hcont_int hqr)
  exact ⟨hconv, hclosed.isCompact⟩

end CorrelatedPolicies

end GeneralMarkovGame

end OptimizationDynamics
