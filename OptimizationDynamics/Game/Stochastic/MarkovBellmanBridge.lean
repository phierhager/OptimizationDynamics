/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.GeneralMarkovGame
public import OptimizationDynamics.Game.Stochastic.Basic
public import OptimizationDynamics.DecisionProcess.General.PolicyIteration
import OptimizationDynamics.DecisionProcess.General.LinearProgramming
import OptimizationDynamics.DecisionProcess.General.ValueIteration
import OptimizationDynamics.Meta.Provenance

/-!
# Markov Best Responses and Bellman Optimality Bridge (`26.12`)

Upgrades Section 26 entry `26.12` (`OptimizationDynamics/Game/Stochastic/Basic.lean`) from
finite discounted Markov games to general measurable-state, compact-metric-action multi-player
stochastic games (`GeneralMarkovGame`), while proving exact compatibility with the finite API
(`[shapley1953]`, `[maitra1996]`, `[puterman1994]`):

* **`stationary_deviation_value_eq_best_response_mdp`**: exact general-measurable analogue of
  `FiniteMarkovGame.policyOperator_bestResponseMDP` and `FiniteMarkovGame.playerValue_deviate`,
  identifying the unilateral deviation operator, unique Bellman value, and Ionescu–Tulcea
  expected return with those of `G.bestResponseMDP κ i`.
* **`markov_best_response_iff_bellman_optimal`**: four-way equivalence for any admissible
  stationary Markov kernel `σ` against stationary opponents `κ` between stationary best-response
  optimality, full-history behavioral best-response optimality across all initial measures `μ₀`,
  equality with `(G.bestResponseMDP κ i).optimalValueBM`, and Bellman fixed-point feasibility.
* **`approx_markov_best_response_of_bellman_residual`**: quantitative two-sided bridge between
  Bellman optimality residuals `‖T_i v - v‖_∞` and unilateral full-history deviation regret
  (including measurable greedy best-response extraction with `2 γ_i δ / (1 - γ_i)` regret).
* **`approx_mpe_iff_coupled_bellman_residual_bound`**: two-sided global approximate Markov
  perfect equilibrium (`ε`-MPE) characterization via coupled Bellman optimality residuals across
  all players `i : ι` (recovering exact MPE at `ε = 0`).
* **`finite_markov_game_to_general_compatibility`**: exact embedding `toGeneralMarkovGame`
  bridging `FiniteMarkovGame` (`OptimizationDynamics.Game.Stochastic.Basic`) into
  `GeneralMarkovGame` with
  pointwise value equality and exact MPE / `ε`-MPE compatibility.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMarkovGame

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace S] [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
  [∀ i, Nonempty (A i)]

/-- Replace player `i`'s stationary Markov kernel in `κ` with `σ`. -/
def replaceStationaryKernel (κ : StationaryProfile ι S A) (i : ι)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] : StationaryProfile ι S A where
  kernel j := if h : j = i then h ▸ σ else κ.kernel j
  isMarkov j := by
    by_cases h : j = i
    · subst h; rw [dite_eq_left rfl]; infer_instance
    · rw [dite_eq_right h]; exact κ.isMarkov j

omit [Fintype ι] [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)] in
private lemma replaceStationaryKernel_self_eq (κ : StationaryProfile ι S A) (i : ι) :
    replaceStationaryKernel κ i (κ.kernel i) = κ := by
  cases κ with
  | mk k mk =>
    dsimp only [replaceStationaryKernel]
    congr 1; funext j; split_ifs with h
    · subst h; rfl
    · rfl

omit [Fintype ι] [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)] in
private lemma replaceStationaryKernel_kernel_eq (κ : StationaryProfile ι S A) (i : ι)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] (s : S) :
    (fun j ↦ (replaceStationaryKernel κ i σ).kernel j s) =
      Function.update (fun j ↦ κ.kernel j s) i (σ s) := by
  funext j; dsimp only [replaceStationaryKernel]
  by_cases h : j = i
  · subst h; rw [dite_eq_left rfl, Function.update_self]
  · rw [dite_eq_right h, Function.update_of_ne h]

omit [Fintype ι] [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)] in
private lemma deviateHistory_stationary_eq (κ : StationaryProfile ι S A) (i : ι)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] :
    deviateHistory (stationaryHistoryProfile κ) i σ
      (fun _ ↦ σ.comap Prod.snd measurable_snd) =
      stationaryHistoryProfile (replaceStationaryKernel κ i σ) := by
  have hi : (deviateHistory (stationaryHistoryProfile κ) i σ
      (fun _ ↦ σ.comap Prod.snd measurable_snd)).initial =
      (stationaryHistoryProfile (replaceStationaryKernel κ i σ)).initial := rfl
  have hc : (deviateHistory (stationaryHistoryProfile κ) i σ
      (fun _ ↦ σ.comap Prod.snd measurable_snd)).continuation =
      (stationaryHistoryProfile (replaceStationaryKernel κ i σ)).continuation := by
    funext n j
    dsimp only [deviateHistory, stationaryHistoryProfile, replaceStationaryKernel]
    by_cases h : j = i
    · subst h; rw [dite_eq_left rfl, dite_eq_left rfl]
    · rw [dite_eq_right h, dite_eq_right h]
  cases hd : deviateHistory (stationaryHistoryProfile κ) i σ
    (fun _ ↦ σ.comap Prod.snd measurable_snd)
  cases hs : stationaryHistoryProfile (replaceStationaryKernel κ i σ)
  rw [hd, hs] at hi hc
  subst hi; subst hc; rfl

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace S] [∀ i, MeasurableSpace (A i)]
  [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)] in
private lemma polish_action (i : ι) : PolishSpace (A i) :=
  have : CompleteSpace (A i) := complete_of_compact
  inferInstance

variable (G : GeneralMarkovGame ι S A)

private lemma optimalValue_le_deviate_return
    (κ : StationaryProfile ι S A) (i : ι)
    (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
    (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
      (S := S) (A := ∀ j, A j) n × S) (A i))
    [∀ n, IsMarkovKernel (τ_cont n)]
    (hinit : ∀ s, τ_init s (G.admissible i s) = 1)
    (hcont : ∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    ∫ s, (G.bestResponseMDP κ i).optimalValueBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i) s ∂μ₀ ≤
      G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀ := by
  obtain ⟨_, _, -, -, hret, hdom⟩ := G.exists_measurable_best_response_against_stationary κ i
  exact (hret μ₀).symm.trans_le (hdom τ_init τ_cont hinit hcont μ₀)

/-- **General unilateral deviation ↔ induced best-response MDP bridge (`26.12`, `[maitra1996]`,
`[shapley1953]`).** For any stationary profile `κ`, player `i`, and Markov kernel `σ`:
1. the player Bellman evaluation operator under `replaceStationaryKernel κ i σ` equals the induced
   `bestResponseMDP` policy operator `(G.bestResponseMDP κ i).policyOperatorBM σ`,
2. the stationary game value equals `(G.bestResponseMDP κ i).policyValueBM σ`,
3. for every initial probability measure `μ₀`, the full-history Ionescu–Tulcea return equals the
   induced MDP discounted return `(G.bestResponseMDP κ i).discountedReturn (stationaryPolicy σ) μ₀`.

This formalization differs from `[maitra1996]` Chapter 4 by connecting `GeneralMarkovGame`
directly to `GeneralMDP.policyOperatorBM` and `GeneralMDP.policyValueBM` on arbitrary measurable
state spaces and state-dependent compact metric Borel action spaces. -/
@[main_result, cite maitra1996 "Chapter 4, induced best-response MDP evaluation"
  (relation := adapted)]
theorem stationary_deviation_value_eq_best_response_mdp
    (κ : StationaryProfile ι S A) (i : ι) (σ : Kernel S (A i)) [IsMarkovKernel σ] :
    (∀ v : BoundedMeasurable S,
      G.playerEvalOperator (replaceStationaryKernel κ i σ) i v =
        (G.bestResponseMDP κ i).policyOperatorBM σ v) ∧
    G.stationaryValue (replaceStationaryKernel κ i σ) i = (G.bestResponseMDP κ i).policyValueBM σ ∧
    (∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
      G.playerReturn (stationaryHistoryProfile (replaceStationaryKernel κ i σ)) i μ₀ =
        (G.bestResponseMDP κ i).discountedReturn (GeneralMDP.stationaryPolicy σ) μ₀) := by
  have hop : ∀ v : BoundedMeasurable S,
      G.playerEvalOperator (replaceStationaryKernel κ i σ) i v =
        (G.bestResponseMDP κ i).policyOperatorBM σ v := by
    intro v; ext s
    change ∫ a, (G.playerMDP i).actionValue v s a
        ∂Measure.pi (fun j ↦ (replaceStationaryKernel κ i σ).kernel j s) =
      ∫ ai, (G.bestResponseMDP κ i).actionValue v s ai ∂σ s
    rw [replaceStationaryKernel_kernel_eq]
    exact G.integral_player_action_value_deviate κ i σ v s
  have hval : G.stationaryValue (replaceStationaryKernel κ i σ) i =
      (G.bestResponseMDP κ i).policyValueBM σ := by
    symm
    refine G.stationaryValue_unique (replaceStationaryKernel κ i σ) i ?_
    rw [hop]
    exact (G.bestResponseMDP κ i).policyValueBM_fixed σ
  refine ⟨hop, hval, fun μ₀ _ ↦ ?_⟩
  rw [G.stationary_profile_value_eq_bellman_fixed_point (replaceStationaryKernel κ i σ) i μ₀, hval,
    (G.bestResponseMDP κ i).discountedReturn_stationary_eq_integral_policyValueBM σ μ₀]

/-- **Four-way Markov best-response ↔ Bellman optimality equivalence (`26.12`, `[shapley1953]`,
`[maitra1996]`).** For any admissible stationary Markov profile `κ`, player `i`, and admissible
Markov kernel `σ : Kernel S (A i)`, the following are equivalent:
1. `σ` minimizes player `i`'s stationary value pointwise over all admissible stationary deviations,
2. `σ` minimizes player `i`'s full-history Ionescu–Tulcea return against every admissible
   full-history behavioral deviation for every initial probability measure `μ₀`,
3. `G.stationaryValue (replaceStationaryKernel κ i σ) i` equals the optimal Bellman value of
   `G.bestResponseMDP κ i`,
4. `G.stationaryValue (replaceStationaryKernel κ i σ) i` is a fixed point of
   `(G.bestResponseMDP κ i).bellmanOperatorBM`.

This formalization differs from `[shapley1953]` by linking stationary optimality, full-history
behavioral optimality, and Bellman fixed-point optimality across arbitrary measurable state spaces
and compact metric Borel action spaces. -/
@[main_result, cite maitra1996 "Chapter 4, best-response and Bellman optimality equivalence"
  (relation := adapted)]
theorem markov_best_response_iff_bellman_optimal
    (κ : StationaryProfile ι S A) (i : ι) (σ : Kernel S (A i)) [IsMarkovKernel σ]
    (hσ : ∀ s, σ s (G.admissible i s) = 1) :
    let M := G.bestResponseMDP κ i
    let hc := G.continuous_bestResponseMDP_cost_right κ i
    let hsw := G.setwiseContinuous_bestResponseMDP κ i
    let vstar := M.optimalValueBM hc hsw
    let vσ := G.stationaryValue (replaceStationaryKernel κ i σ) i
    ((∀ (σ' : Kernel S (A i)) [IsMarkovKernel σ'],
        (∀ s, σ' s (G.admissible i s) = 1) →
        vσ ≤ G.stationaryValue (replaceStationaryKernel κ i σ') i) ↔
     (vσ = vstar)) ∧
    ((∀ (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
        (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := ∀ j, A j) n × S) (A i))
        [∀ n, IsMarkovKernel (τ_cont n)],
        (∀ s, τ_init s (G.admissible i s) = 1) →
        (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
        ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
          G.playerReturn (stationaryHistoryProfile (replaceStationaryKernel κ i σ)) i μ₀ ≤
            G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀) ↔
     (vσ = vstar)) ∧
    (vσ = vstar ↔ Function.IsFixedPt (M.bellmanOperatorBM hc hsw) vσ) := by
  have : PolishSpace (A i) := polish_action (A := A) i
  intro M hc hsw vstar vσ
  have hdev := G.stationary_deviation_value_eq_best_response_mdp κ i σ
  have hvσ_eq : vσ = M.policyValueBM σ := hdev.2.1
  have hvstar_le_σ : vstar ≤ vσ := by
    rw [hvσ_eq]
    intro s
    have h1 := G.optimalValue_le_deviate_return κ i σ
      (fun _ ↦ σ.comap Prod.snd measurable_snd)
      hσ (fun _ hs ↦ by rw [Kernel.comap_apply]; exact hσ hs.2) (Measure.dirac s)
    rw [deviateHistory_stationary_eq, hdev.2.2 (Measure.dirac s),
      M.discountedReturn_stationary_eq_integral_policyValueBM σ (Measure.dirac s),
      integral_dirac' _ s (M.policyValueBM σ).stronglyMeasurable,
      integral_dirac' _ s vstar.stronglyMeasurable] at h1
    exact h1
  obtain ⟨f, hf, hmem, hval_f, hret_f, -⟩ :=
    G.exists_measurable_best_response_against_stationary κ i
  have hf_adm : ∀ s, Kernel.deterministic f hf s (G.admissible i s) = 1 := fun s ↦ by
    rw [Kernel.deterministic_apply,
      Measure.dirac_apply' _ (G.isCompact_admissible i s).isClosed.measurableSet]
    simp [hmem s]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro hopt
    have hle := hopt (Kernel.deterministic f hf) hf_adm
    exact le_antisymm (hle.trans_eq hval_f) hvstar_le_σ
  · intro heq σ' _ hσ'
    have hdev' := (G.stationary_deviation_value_eq_best_response_mdp κ i σ').2.1
    rw [heq, hdev']
    intro s
    have h1 := G.optimalValue_le_deviate_return κ i σ'
      (fun _ ↦ σ'.comap Prod.snd measurable_snd)
      hσ' (fun _ hs ↦ by rw [Kernel.comap_apply]; exact hσ' hs.2) (Measure.dirac s)
    rw [deviateHistory_stationary_eq,
      (G.stationary_deviation_value_eq_best_response_mdp κ i σ').2.2 (Measure.dirac s),
      M.discountedReturn_stationary_eq_integral_policyValueBM σ' (Measure.dirac s),
      integral_dirac' _ s (M.policyValueBM σ').stronglyMeasurable,
      integral_dirac' _ s vstar.stronglyMeasurable] at h1
    exact h1
  · intro hopt
    ext s
    refine le_antisymm ?_ (hvstar_le_σ s)
    have hle := hopt (Kernel.deterministic f hf)
      (fun _ ↦ (Kernel.deterministic f hf).comap Prod.snd measurable_snd)
      hf_adm (fun _ hs ↦ by rw [Kernel.comap_apply]; exact hf_adm hs.2) (Measure.dirac s)
    have hret_f' : G.playerReturn
        (stationaryHistoryProfile (replaceStationaryKernel κ i (Kernel.deterministic f hf)))
        i (Measure.dirac s) = ∫ s', vstar s' ∂Measure.dirac s := hret_f (Measure.dirac s)
    rw [deviateHistory_stationary_eq,
      G.stationary_profile_value_eq_bellman_fixed_point
        (replaceStationaryKernel κ i σ) i (Measure.dirac s),
      hret_f',
      integral_dirac' _ s vσ.stronglyMeasurable,
      integral_dirac' _ s vstar.stronglyMeasurable] at hle
    exact hle
  · intro heq τ_init _ τ_cont _ hinit hcont μ₀ _
    rw [G.stationary_profile_value_eq_bellman_fixed_point (replaceStationaryKernel κ i σ) i μ₀]
    change ∫ s, vσ s ∂μ₀ ≤ _
    rw [heq]
    exact G.optimalValue_le_deviate_return κ i τ_init τ_cont hinit hcont μ₀
  · exact ⟨fun h ↦ h ▸ M.optimalValueBM_fixed hc hsw,
      fun h ↦ M.optimalValueBM_unique hc hsw h⟩

/-- **Quantitative approximate best-response ↔ Bellman residual bridge (`26.12`, `[puterman1994]`,
`[maitra1996]`).** For any stationary profile `κ` and player `i`:
1. Given any value approximation `v : BoundedMeasurable S`, measurable Berge selection extracts a
   Borel-measurable deterministic policy `f : S → A i` whose unilateral deviation return is within
   `2 γ_i ‖T_i v - v‖_∞ / (1 - γ_i)` of every admissible full-history behavioral deviation across
   every initial probability measure `μ₀`.
2. For any admissible stationary kernel `σ`, the Bellman residual `‖T_i v^σ - v^σ‖_∞` gives exact
   two-sided bounds on unilateral deviation regret:
   - upper: `V^{κ_{-i}, σ}(μ₀) - V^{κ_{-i}, τ}(μ₀) ≤ (1 - γ_i)⁻¹ ‖T_i v^σ - v^σ‖_∞` for every
     admissible full-history behavioral deviation `τ` and initial probability measure `μ₀`;
   - lower: `‖T_i v^σ - v^σ‖_∞ ≤ ‖v^σ - v_i*‖_∞`, with `v^σ s - v_i* s` attained by an admissible
     deterministic stationary deviation at every state `s`.

This formalization differs from `[puterman1994]` Theorem 6.3.3 by lifting the residual
certificate directly to unilateral full-history deviations in `GeneralMarkovGame`. -/
@[main_result, cite puterman1994 "Theorem 6.3.3, Bellman residual best-response bound"
  (relation := adapted)]
theorem approx_markov_best_response_of_bellman_residual
    (κ : StationaryProfile ι S A) (i : ι) (v : BoundedMeasurable S)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] (hσ : ∀ s, σ s (G.admissible i s) = 1) :
    let M := G.bestResponseMDP κ i
    let hc := G.continuous_bestResponseMDP_cost_right κ i
    let hsw := G.setwiseContinuous_bestResponseMDP κ i
    let T := M.bellmanOperatorBM hc hsw
    let vσ := G.stationaryValue (replaceStationaryKernel κ i σ) i
    (∃ (f : S → A i) (hf : Measurable f),
      (∀ s, f s ∈ G.admissible i s) ∧
      ∀ (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
        (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := ∀ j, A j) n × S) (A i))
        [∀ n, IsMarkovKernel (τ_cont n)],
        (∀ s, τ_init s (G.admissible i s) = 1) →
        (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
        ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
          G.playerReturn (stationaryHistoryProfile
            (replaceStationaryKernel κ i (Kernel.deterministic f hf))) i μ₀ ≤
          G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀ +
            2 * (G.discount i : ℝ) * ‖T v - v‖ / (1 - (G.discount i : ℝ))) ∧
    (∀ (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
      (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
        (S := S) (A := ∀ j, A j) n × S) (A i))
      [∀ n, IsMarkovKernel (τ_cont n)],
      (∀ s, τ_init s (G.admissible i s) = 1) →
      (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
      ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
        G.playerReturn (stationaryHistoryProfile (replaceStationaryKernel κ i σ)) i μ₀ ≤
          G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀ +
            ‖T vσ - vσ‖ / (1 - (G.discount i : ℝ))) ∧
    (∃ (g : S → A i) (hg : Measurable g),
      (∀ s, g s ∈ G.admissible i s) ∧
      ∀ s, 0 ≤ vσ s - T vσ s ∧
        vσ s - T vσ s ≤
          vσ s - G.stationaryValue
            (replaceStationaryKernel κ i (Kernel.deterministic g hg)) i s) := by
  have : PolishSpace (A i) := polish_action (A := A) i
  intro M hc hsw T vσ
  let vstar := M.optimalValueBM hc hsw
  have h1 : ∃ (f : S → A i) (hf : Measurable f),
      (∀ s, f s ∈ G.admissible i s) ∧
      ∀ (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
        (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := ∀ j, A j) n × S) (A i))
        [∀ n, IsMarkovKernel (τ_cont n)],
        (∀ s, τ_init s (G.admissible i s) = 1) →
        (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
        ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
          G.playerReturn (stationaryHistoryProfile
            (replaceStationaryKernel κ i (Kernel.deterministic f hf))) i μ₀ ≤
          G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀ +
            2 * (G.discount i : ℝ) * ‖T v - v‖ / (1 - (G.discount i : ℝ)) := by
    obtain ⟨f, hf, hmem, _, hret⟩ := M.exists_greedy_policy_suboptimality_le_BM hc hsw v
    refine ⟨f, hf, hmem, fun τ_init _ τ_cont _ hinit hcont μ₀ _ ↦ ?_⟩
    rw [(G.stationary_deviation_value_eq_best_response_mdp κ i (Kernel.deterministic f hf)).2.2 μ₀]
    have hopt_le := G.optimalValue_le_deviate_return κ i τ_init τ_cont hinit hcont μ₀
    have hret' : (G.bestResponseMDP κ i).discountedReturn
        (GeneralMDP.stationaryPolicy (Kernel.deterministic f hf)) μ₀ ≤
      ∫ s, (G.bestResponseMDP κ i).optimalValueBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i) s ∂μ₀ +
        2 * (G.discount i : ℝ) * ‖T v - v‖ / (1 - (G.discount i : ℝ)) := by
      exact hret μ₀
    linarith [hret', hopt_le]
  have h2 : ∀ (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
      (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
        (S := S) (A := ∀ j, A j) n × S) (A i))
      [∀ n, IsMarkovKernel (τ_cont n)],
      (∀ s, τ_init s (G.admissible i s) = 1) →
      (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
      ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
        G.playerReturn (stationaryHistoryProfile (replaceStationaryKernel κ i σ)) i μ₀ ≤
          G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀ +
            ‖T vσ - vσ‖ / (1 - (G.discount i : ℝ)) := by
    intro τ_init _ τ_cont _ hinit hcont μ₀ _
    have hcont_op := M.bellmanOperatorBM_contracting hc hsw
    have herr : ‖vσ - vstar‖ ≤ ‖T vσ - vσ‖ / (1 - (G.discount i : ℝ)) := by
      have h := hcont_op.dist_fixedPoint_le vσ
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev vσ (M.bellmanOperatorBM hc hsw vσ)] at h
      exact h
    have hpt : ∀ s, vσ s ≤ vstar s + ‖T vσ - vσ‖ / (1 - (G.discount i : ℝ)) := fun s ↦ by
      have habs : |vσ s - vstar s| ≤ ‖vσ - vstar‖ := (vσ - vstar).abs_apply_le_norm s
      linarith [(abs_le.mp habs).2, herr]
    have hint : ∫ s, vσ s ∂μ₀ ≤
        ∫ s, (vstar s + ‖T vσ - vσ‖ / (1 - (G.discount i : ℝ))) ∂μ₀ :=
      integral_mono (vσ.integrable μ₀) ((vstar.integrable μ₀).add (integrable_const _)) hpt
    rw [integral_add (vstar.integrable μ₀) (integrable_const _), integral_const] at hint
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hint
    rw [G.stationary_profile_value_eq_bellman_fixed_point (replaceStationaryKernel κ i σ) i μ₀]
    have hopt_le := G.optimalValue_le_deviate_return κ i τ_init τ_cont hinit hcont μ₀
    linarith [hint, hopt_le]
  have h3 : ∃ (g : S → A i) (hg : Measurable g),
      (∀ s, g s ∈ G.admissible i s) ∧
      ∀ s, 0 ≤ vσ s - T vσ s ∧
        vσ s - T vσ s ≤
          vσ s - G.stationaryValue
            (replaceStationaryKernel κ i (Kernel.deterministic g hg)) i s := by
    obtain ⟨g, hg, hmem, hval_g, -, -⟩ :=
      G.exists_measurable_best_response_against_stationary κ i
    refine ⟨g, hg, hmem, fun s ↦ ?_⟩
    have hvσ_eq : vσ = M.policyValueBM σ :=
      (G.stationary_deviation_value_eq_best_response_mdp κ i σ).2.1
    have hT_le_σ : T vσ s ≤ vσ s := by
      have hfix : M.policyOperatorBM σ vσ s = vσ s := by
        rw [hvσ_eq]
        exact congrArg (fun fn : BoundedMeasurable S ↦ fn s) (M.policyValueBM_fixed σ)
      rw [← hfix]
      change M.bellmanFun vσ s ≤ ∫ a, M.actionValue vσ s a ∂σ s
      have hc_a : Continuous (M.actionValue vσ s) := M.continuous_actionValue_right hc hsw vσ s
      have hi_a : Integrable (M.actionValue vσ s) (σ s) :=
        hc_a.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hbdd := ((M.isCompact_admissible s).image_of_continuousOn hc_a.continuousOn).bddBelow
      have hae : (fun _ ↦ M.bellmanFun vσ s) ≤ᵐ[σ s] M.actionValue vσ s := by
        have hcompl : σ s (G.admissible i s)ᶜ = 0 := by
          rw [measure_compl (G.isCompact_admissible i s).isClosed.measurableSet
                (measure_ne_top _ _), hσ s, measure_univ, tsub_self]
        have hnull : σ s {a : A i | ¬ M.bellmanFun vσ s ≤ M.actionValue vσ s a} = 0 :=
          measure_mono_null (fun a ha hmem_a ↦ ha (csInf_le hbdd ⟨a, hmem_a, rfl⟩)) hcompl
        exact ae_iff.mpr hnull
      have hm := integral_mono_ae (integrable_const _) hi_a hae
      simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        one_mul] using hm
    have hvstar_le_T : vstar s ≤ T vσ s := by
      have hvstar_le : vstar ≤ vσ := by
        rw [hvσ_eq]
        intro s'
        have hself := G.optimalValue_le_deviate_return κ i σ
          (fun _ ↦ σ.comap Prod.snd measurable_snd) hσ
          (fun _ hs ↦ by rw [Kernel.comap_apply]; exact hσ hs.2) (Measure.dirac s')
        rw [deviateHistory_stationary_eq,
          (G.stationary_deviation_value_eq_best_response_mdp κ i σ).2.2 (Measure.dirac s'),
          M.discountedReturn_stationary_eq_integral_policyValueBM σ (Measure.dirac s'),
          integral_dirac' _ s' (M.policyValueBM σ).stronglyMeasurable,
          integral_dirac' _ s' vstar.stronglyMeasurable] at hself
        exact hself
      have hmono : M.bellmanOperatorBM hc hsw vstar ≤ M.bellmanOperatorBM hc hsw vσ :=
        M.bellmanOperatorBM_mono hc hsw hvstar_le
      have hfx : M.bellmanOperatorBM hc hsw vstar s = vstar s :=
        congrArg (fun fn : BoundedMeasurable S ↦ fn s) (M.optimalValueBM_fixed hc hsw)
      exact hfx.symm.trans_le (hmono s)
    refine ⟨sub_nonneg.mpr hT_le_σ, ?_⟩
    have hvg :
        G.stationaryValue (replaceStationaryKernel κ i (Kernel.deterministic g hg)) i s =
          vstar s :=
      congrArg (fun fn : BoundedMeasurable S ↦ fn s) hval_g
    rw [hvg]
    linarith [hvstar_le_T]
  exact ⟨h1, h2, h3⟩

/-- **Global approximate MPE ↔ coupled Bellman residual bridge (`26.12`, `[shapley1953]`,
`[puterman1994]`).** For any admissible stationary Markov profile `κ` and `ε : ℝ`:
1. If every player's coupled Bellman optimality residual satisfies
   `‖T_i v_i^κ - v_i^κ‖_∞ ≤ ε * (1 - γ_i)`, then `κ` is an `ε`-MPE against every admissible
   full-history behavioral deviation across every initial probability measure `μ₀`.
2. Conversely, if `κ` is an `ε`-MPE against all admissible full-history behavioral deviations, then
   every player's coupled Bellman optimality residual satisfies `‖T_i v_i^κ - v_i^κ‖_∞ ≤ ε`.

This formalization differs from `[shapley1953]` by certifying exact two-sided approximate
Markov perfection via player-specific coupled Bellman residuals on arbitrary measurable state
spaces. -/
@[main_result, cite puterman1994 "Theorem 6.3.3, coupled Bellman residual MPE bound"
  (relation := adapted)]
theorem approx_mpe_iff_coupled_bellman_residual_bound [Nonempty S]
    (κ : StationaryProfile ι S A) (hadm : ∀ i s, κ.kernel i s (G.admissible i s) = 1) (ε : ℝ) :
    ((∀ i, ‖(G.bestResponseMDP κ i).bellmanOperatorBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i)
          (G.stationaryValue κ i) - G.stationaryValue κ i‖ ≤ ε * (1 - (G.discount i : ℝ))) →
      ∀ (i : ι) (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
        (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := ∀ j, A j) n × S) (A i))
        [∀ n, IsMarkovKernel (τ_cont n)],
        (∀ s, τ_init s (G.admissible i s) = 1) →
        (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
        ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
          G.playerReturn (stationaryHistoryProfile κ) i μ₀ ≤
            G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀ +
              ε) ∧
    ((∀ (i : ι) (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
        (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := ∀ j, A j) n × S) (A i))
        [∀ n, IsMarkovKernel (τ_cont n)],
        (∀ s, τ_init s (G.admissible i s) = 1) →
        (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
        ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
          G.playerReturn (stationaryHistoryProfile κ) i μ₀ ≤
            G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀ +
              ε) →
      ∀ i, ‖(G.bestResponseMDP κ i).bellmanOperatorBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i)
          (G.stationaryValue κ i) - G.stationaryValue κ i‖ ≤ ε) := by
  have h1m : ∀ i, 0 < 1 - (G.discount i : ℝ) := fun i ↦ sub_pos.mpr (G.discount_lt_one i)
  refine ⟨fun hres i τ_init _ τ_cont _ hinit hcont μ₀ _ ↦ ?_, fun hmpe i ↦ ?_⟩
  · have hbr := (G.approx_markov_best_response_of_bellman_residual κ i
      (G.stationaryValue κ i) (κ.kernel i) (hadm i)).2.1 τ_init τ_cont hinit hcont μ₀
    have hself := replaceStationaryKernel_self_eq κ i
    rw [hself] at hbr
    have hdiv : ‖(G.bestResponseMDP κ i).bellmanOperatorBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i)
        (G.stationaryValue κ i) - G.stationaryValue κ i‖ / (1 - (G.discount i : ℝ)) ≤ ε :=
      (div_le_iff₀ (h1m i)).mpr (hres i)
    linarith [hbr, hdiv]
  · obtain ⟨g, hg, hmem, hg_bd⟩ := (G.approx_markov_best_response_of_bellman_residual κ i
      (G.stationaryValue κ i) (κ.kernel i) (hadm i)).2.2
    have hself := replaceStationaryKernel_self_eq κ i
    rw [hself] at hg_bd
    have hε_nn : 0 ≤ ε := by
      have hg_adm : ∀ s, Kernel.deterministic g hg s (G.admissible i s) = 1 := fun s ↦ by
        rw [Kernel.deterministic_apply,
          Measure.dirac_apply' _ (G.isCompact_admissible i s).isClosed.measurableSet]
        simp [hmem s]
      have h0 := hmpe i (κ.kernel i) (fun _ ↦ (κ.kernel i).comap Prod.snd measurable_snd)
        (hadm i) (fun _ hs ↦ by rw [Kernel.comap_apply]; exact hadm i hs.2)
        (Measure.dirac (Classical.arbitrary S))
      have hEq : deviateHistory (stationaryHistoryProfile κ) i (κ.kernel i)
          (fun _ ↦ (κ.kernel i).comap Prod.snd measurable_snd) = stationaryHistoryProfile κ := by
        rw [deviateHistory_stationary_eq, replaceStationaryKernel_self_eq]
      rw [hEq] at h0; linarith
    refine (BoundedMeasurable.norm_le_iff hε_nn).mpr fun s ↦ ?_
    have hnn := (hg_bd s).1
    have hle_g := (hg_bd s).2
    have hg_adm : ∀ s', Kernel.deterministic g hg s' (G.admissible i s') = 1 := fun s' ↦ by
      rw [Kernel.deterministic_apply,
        Measure.dirac_apply' _ (G.isCompact_admissible i s').isClosed.measurableSet]
      simp [hmem s']
    have hret := hmpe i (Kernel.deterministic g hg)
      (fun _ ↦ (Kernel.deterministic g hg).comap Prod.snd measurable_snd)
      hg_adm (fun _ hs ↦ by rw [Kernel.comap_apply]; exact hg_adm hs.2) (Measure.dirac s)
    rw [deviateHistory_stationary_eq,
      G.stationary_profile_value_eq_bellman_fixed_point κ i (Measure.dirac s),
      G.stationary_profile_value_eq_bellman_fixed_point
        (replaceStationaryKernel κ i (Kernel.deterministic g hg)) i (Measure.dirac s),
      integral_dirac' _ s (G.stationaryValue κ i).stronglyMeasurable,
      integral_dirac' _ s (G.stationaryValue
        (replaceStationaryKernel κ i (Kernel.deterministic g hg)) i).stronglyMeasurable] at hret
    change |(G.bestResponseMDP κ i).bellmanOperatorBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i)
        (G.stationaryValue κ i) s - G.stationaryValue κ i s| ≤ ε
    rw [abs_sub_comm, abs_of_nonneg hnn]
    linarith [hle_g, hret]

end OptimizationDynamics.GeneralMarkovGame

namespace OptimizationDynamics.FiniteMarkovGame

open OptimizationDynamics.GeneralMarkovGame

variable {I S : Type*} {A : I → Type*} [Fintype I] [DecidableEq I] [Fintype S] [Nonempty S]
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [∀ i, MetricSpace (A i)] [∀ i, DiscreteTopology (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]

/-- Convert a finite probability vector on a finite discrete measurable space into a `Measure`. -/
noncomputable def toFiniteMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    (p : {q : α → ℝ // q ∈ simplex α}) : Measure α :=
  ∑ a : α, ENNReal.ofReal (p.1 a) • Measure.dirac a

instance isProb_toFiniteMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    (p : {q : α → ℝ // q ∈ simplex α}) :
    IsProbabilityMeasure (toFiniteMeasure p) := by
  refine ⟨?_⟩
  simp only [toFiniteMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ p.2.1 a), p.2.2, ENNReal.ofReal_one]

private lemma integral_toFiniteMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : {q : α → ℝ // q ∈ simplex α}) (f : α → ℝ) :
    ∫ a, f a ∂toFiniteMeasure p = FiniteProbability.expectation p.1 f := by
  simp only [toFiniteMeasure, FiniteProbability.expectation]
  rw [integral_finsetSum_measure (fun a _ ↦
    (integrable_dirac (by norm_num : ‖f a‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_smul_measure, integral_dirac' _ a (measurable_of_countable f).stronglyMeasurable,
    ENNReal.toReal_ofReal (p.2.1 a), smul_eq_mul]

/-- Embed a `FiniteMarkovGame` into `GeneralMarkovGame` with discrete finite state/action spaces. -/
noncomputable def toGeneralMarkovGame (G : FiniteMarkovGame I S A) : GeneralMarkovGame I S A where
  transition := Kernel.ofFunOfCountable fun p : S × (∀ i, A i) ↦
    toFiniteMeasure ⟨G.transition p.1 p.2, G.transition_mem p.1 p.2⟩
  isMarkov_transition := ⟨fun p ↦ by
    change IsProbabilityMeasure (toFiniteMeasure _)
    infer_instance⟩
  admissible _ _ := Set.univ
  nonempty_admissible _ _ := Set.univ_nonempty
  isCompact_admissible _ _ := isCompact_univ
  isEffrosMeasurable_admissible _ := Correspondence.isEffrosMeasurable_const Set.univ
  cost := G.cost
  measurable_cost _ := measurable_of_countable _
  continuous_cost_right _ _ := continuous_of_discreteTopology
  bounded_cost i := ⟨∑ p : S × (∀ j, A j), |G.cost i p.1 p.2|, fun s a ↦
    Finset.single_le_sum (f := fun p : S × (∀ j, A j) ↦ |G.cost i p.1 p.2|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (s, a))⟩
  discount _ := G.discount
  discount_lt_one _ := G.discount_lt_one
  setwiseContinuous_transition _ _ := continuous_of_discreteTopology

/-- Embed a finite stationary policy profile into `GeneralMarkovGame.StationaryProfile`. -/
noncomputable def toStationaryProfile (π : PolicyProfile (S := S) (A := A)) :
    StationaryProfile I S A where
  kernel i := Kernel.ofFunOfCountable fun s ↦ toFiniteMeasure (π i s)
  isMarkov i := ⟨fun s ↦ by
    change IsProbabilityMeasure (toFiniteMeasure _)
    infer_instance⟩

private lemma toFiniteMeasure_pi {α : I → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, DiscreteMeasurableSpace (α i)]
    (p : ∀ i, {q : α i → ℝ // q ∈ simplex (α i)}) :
    Measure.pi (fun i ↦ toFiniteMeasure (p i)) =
      toFiniteMeasure ⟨Game.productDistribution (fun i ↦ (p i).1),
        Game.productDistribution_mem (fun i ↦ (p i).2)⟩ := by
  classical
  refine Measure.pi_eq (μ := fun i ↦ toFiniteMeasure (p i)) fun t _ ↦ ?_
  have hterm : ∀ b : ∀ i, α i,
      (ENNReal.ofReal (Game.productDistribution (fun i ↦ (p i).1) b) •
        Measure.dirac b) (Set.univ.pi t) =
      if b ∈ Set.univ.pi t then ∏ i, ENNReal.ofReal ((p i).1 (b i)) else 0 := fun b ↦ by
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete)]
    by_cases hb : b ∈ Set.univ.pi t
    · simp only [Set.indicator_of_mem hb, Pi.one_apply, mul_one, ite_eq_left hb]
      exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (p i).2.1 (b i)
    · simp [hb]
  calc toFiniteMeasure ⟨Game.productDistribution (fun i ↦ (p i).1),
          Game.productDistribution_mem (fun i ↦ (p i).2)⟩ (Set.univ.pi t)
      = ∑ b : ∀ i, α i, if b ∈ Set.univ.pi t then
          ∏ i, ENNReal.ofReal ((p i).1 (b i)) else 0 := by
          simp only [toFiniteMeasure, Measure.coe_finsetSum, Finset.sum_apply, hterm]
    _ = ∏ i, ∑ a : α i, if a ∈ t i then ENNReal.ofReal ((p i).1 a) else 0 := by
          rw [Fintype.prod_sum]
          simp only [Finset.prod_ite_zero, Set.mem_pi, Set.mem_univ, forall_true_left]
          congr 1; funext b; by_cases hb : ∀ i, b i ∈ t i <;> simp [hb]
    _ = ∏ i, toFiniteMeasure (p i) (t i) := Finset.prod_congr rfl fun i _ ↦ by
          simp only [toFiniteMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
            smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases ha : a ∈ t i <;> simp [ha]

omit [Nonempty S] in
/-- **Finite-to-general Markov game Bellman compatibility bridge (`26.12`, `[shapley1953]`,
`[maitra1996]`).** Embedding a `FiniteMarkovGame` into `GeneralMarkovGame`:
1. preserves every player's stationary Bellman value pointwise:
   `G.toGeneralMarkovGame.stationaryValue (toStationaryProfile π) i s = G.playerValue π i s`,
2. preserves stationary Markov perfection identically: `G.IsMarkovPerfect π` iff no unilateral
   admissible full-history behavioral deviation improves any player's return for any initial
   probability measure `μ₀` in `G.toGeneralMarkovGame`.

This formalization differs from `[shapley1953]` by proving exact functorial agreement between
`FiniteMarkovGame` (`OptimizationDynamics.Game.Stochastic.Basic`) and `GeneralMarkovGame`
(`OptimizationDynamics.Game.Stochastic.GeneralMarkovGame`). -/
@[main_result, cite shapley1953 "Stochastic games, finite-to-general compatibility"
  (relation := adapted)]
theorem finite_markov_game_to_general_compatibility (G : FiniteMarkovGame I S A)
    (π : PolicyProfile (S := S) (A := A)) :
    (∀ i s, G.toGeneralMarkovGame.stationaryValue (toStationaryProfile π) i s =
      G.playerValue π i s) ∧
    (G.IsMarkovPerfect π ↔
      ∀ (i : I) (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
        (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := ∀ j, A j) n × S) (A i))
        [∀ n, IsMarkovKernel (τ_cont n)],
        (∀ s, τ_init s (G.toGeneralMarkovGame.admissible i s) = 1) →
        (∀ n hs, τ_cont n hs (G.toGeneralMarkovGame.admissible i hs.2) = 1) →
        ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
          G.toGeneralMarkovGame.playerReturn (stationaryHistoryProfile (toStationaryProfile π))
              i μ₀ ≤
            G.toGeneralMarkovGame.playerReturn
              (deviateHistory (stationaryHistoryProfile (toStationaryProfile π)) i τ_init τ_cont)
              i μ₀) := by
  have hval_eq : ∀ (ρ : PolicyProfile (S := S) (A := A)) (i : I) (s : S),
      G.toGeneralMarkovGame.stationaryValue (toStationaryProfile ρ) i s =
        G.playerValue ρ i s := by
    intro ρ i s
    let v : BoundedMeasurable S :=
      { toFun := G.playerValue ρ i
        measurable_toFun := measurable_of_countable _
        exists_bound := ⟨∑ s' : S, |G.playerValue ρ i s'|, fun s' ↦
          Finset.single_le_sum (f := fun s' ↦ |G.playerValue ρ i s'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s')⟩ }
    have hv_eq : v = G.toGeneralMarkovGame.stationaryValue (toStationaryProfile ρ) i := by
      refine G.toGeneralMarkovGame.stationaryValue_unique (toStationaryProfile ρ) i ?_
      ext s'
      have hact : ∀ b : ∀ j, A j,
          (G.toGeneralMarkovGame.playerMDP i).actionValue v s' b =
            (G.playerMDP i).actionValue (G.playerValue ρ i) s' b := fun b ↦ by
        change G.cost i s' b + (G.discount : ℝ) *
            ∫ t, G.playerValue ρ i t ∂toFiniteMeasure ⟨G.transition s' b, G.transition_mem s' b⟩ =
          G.cost i s' b + (G.discount : ℝ) *
            FiniteProbability.expectation (G.transition s' b) (G.playerValue ρ i)
        rw [integral_toFiniteMeasure]
      change ∫ b, (G.toGeneralMarkovGame.playerMDP i).actionValue v s' b
          ∂Measure.pi (fun j ↦ toFiniteMeasure (ρ j s')) = G.playerValue ρ i s'
      simp_rw [hact]
      rw [toFiniteMeasure_pi, integral_toFiniteMeasure]
      exact congrFun ((G.playerMDP i).policyValue_fixed (jointPolicy ρ)) s'
    exact (congrArg (fun fn : BoundedMeasurable S ↦ fn s) hv_eq).symm
  refine ⟨hval_eq π, ?_⟩
  have hgen := G.toGeneralMarkovGame.is_markov_perfect_iff_bellman_best_response_general
    (toStationaryProfile π) (fun _ _ ↦ measure_univ)
  rw [hgen, G.isMarkovPerfect_iff_bellman_best_response π]
  refine forall_congr' fun i ↦ ?_
  have hbr_eq : ∀ s : S,
      ((G.toGeneralMarkovGame.bestResponseMDP (toStationaryProfile π) i).optimalValueBM
        (G.toGeneralMarkovGame.continuous_bestResponseMDP_cost_right (toStationaryProfile π) i)
        (G.toGeneralMarkovGame.setwiseContinuous_bestResponseMDP (toStationaryProfile π) i)) s =
      (G.bestResponseMDP π i).optimalValue s := by
    let w : BoundedMeasurable S :=
      { toFun := (G.bestResponseMDP π i).optimalValue
        measurable_toFun := measurable_of_countable _
        exists_bound := ⟨∑ s' : S, |(G.bestResponseMDP π i).optimalValue s'|, fun s' ↦
          Finset.single_le_sum (f := fun s' ↦ |(G.bestResponseMDP π i).optimalValue s'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s')⟩ }
    have hw_eq : w =
        (G.toGeneralMarkovGame.bestResponseMDP (toStationaryProfile π) i).optimalValueBM
        (G.toGeneralMarkovGame.continuous_bestResponseMDP_cost_right (toStationaryProfile π) i)
        (G.toGeneralMarkovGame.setwiseContinuous_bestResponseMDP (toStationaryProfile π) i) := by
      refine (G.toGeneralMarkovGame.bestResponseMDP (toStationaryProfile π) i).optimalValueBM_unique
        _ _ ?_
      ext s'
      have hact : ∀ a : A i,
          (G.toGeneralMarkovGame.bestResponseMDP (toStationaryProfile π) i).actionValue w s' a =
            (G.bestResponseMDP π i).actionValue (G.bestResponseMDP π i).optimalValue s' a := by
        classical
        intro a
        have h1 := G.toGeneralMarkovGame.integral_player_action_value_deviate
          (toStationaryProfile π) i (Kernel.deterministic (fun _ ↦ a) measurable_const) w s'
        rw [Kernel.deterministic_apply,
          integral_dirac' _ a (measurable_of_countable _).stronglyMeasurable] at h1
        rw [← h1]
        have hupd : Function.update (fun j ↦ ((toStationaryProfile π).kernel j) s') i
              (Measure.dirac a) =
            fun j ↦ toFiniteMeasure ⟨Game.deviate (mixedAt π s') i (Pi.single a 1) j, by
              by_cases hj : j = i
              · subst hj; simpa using Game.single_mem_simplex a
              · simpa only [Game.deviate_of_ne _ hj, mixedAt] using (π j s').2⟩ := by
          funext j; by_cases hj : j = i
          · subst hj
            simp only [Function.update_self, toFiniteMeasure]
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hb; simp [Pi.single_eq_of_ne hb]
            · intro ha; exact (ha (Finset.mem_univ a)).elim
          · simp only [Function.update_of_ne hj, Game.deviate_of_ne _ hj, mixedAt]
            rfl
        rw [hupd, toFiniteMeasure_pi, integral_toFiniteMeasure]
        have hQ : (fun b : ∀ j, A j ↦
            (G.toGeneralMarkovGame.playerMDP i).actionValue w s' b) =
            (G.playerMDP i).actionValue (G.bestResponseMDP π i).optimalValue s' :=
          funext fun b ↦ by
            change G.cost i s' b + (G.discount : ℝ) *
                ∫ t, (G.bestResponseMDP π i).optimalValue t
                  ∂toFiniteMeasure ⟨G.transition s' b, G.transition_mem s' b⟩ = _
            rw [integral_toFiniteMeasure]; rfl
        have hexp : FiniteProbability.expectation
            (Game.productDistribution fun j ↦ Game.deviate (mixedAt π s') i (Pi.single a 1) j)
            ((G.toGeneralMarkovGame.playerMDP i).actionValue w s') =
          FiniteProbability.expectation
            (Game.productDistribution fun j ↦ Game.deviate (mixedAt π s') i (Pi.single a 1) j)
            ((G.playerMDP i).actionValue (G.bestResponseMDP π i).optimalValue s') :=
          congrArg _ hQ
        exact hexp.trans (G.actionValue_bestResponseMDP π i _ s' a).symm
      change sInf ((fun a ↦
          (G.toGeneralMarkovGame.bestResponseMDP (toStationaryProfile π) i).actionValue w s' a) ''
            Set.univ) =
        (G.bestResponseMDP π i).optimalValue s'
      simp_rw [hact]
      have hmin : sInf ((fun a ↦
            (G.bestResponseMDP π i).actionValue (G.bestResponseMDP π i).optimalValue s' a) ''
              Set.univ) =
          (G.bestResponseMDP π i).bellmanOperator (G.bestResponseMDP π i).optimalValue s' := by
        rw [Set.image_univ]
        let f := (G.bestResponseMDP π i).actionValue (G.bestResponseMDP π i).optimalValue s'
        refine le_antisymm ?_ ?_
        · refine Finset.le_inf' Finset.univ_nonempty f fun a _ ↦ ?_
          exact csInf_le (Set.toFinite _).bddBelow ⟨a, rfl⟩
        · exact le_csInf (Set.range_nonempty f) fun _ ⟨a, ha⟩ ↦
            ha ▸ Finset.inf'_le f (Finset.mem_univ a)
      rw [hmin]
      exact congrFun (G.bestResponseMDP π i).optimalValue_fixed s'
    exact fun s' ↦ (congrArg (fun fn : BoundedMeasurable S ↦ fn s') hw_eq).symm
  constructor
  · intro heq; ext s; rw [hval_eq π i s, heq, hbr_eq s]
  · intro heq; ext s; rw [← hval_eq π i s, heq, ← hbr_eq s]

end OptimizationDynamics.FiniteMarkovGame
