/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.Prod
public import OptimizationDynamics.DecisionProcess.General.AverageRewardOptimality
public import OptimizationDynamics.Game.Stochastic.GeneralActionValueAndGap

/-! # Average-reward stochastic games, approximation, and perturbation sensitivity
(`17.33`, `17.37`, `17.38`)

Builds directly on `OptimizationDynamics.Game.Stochastic.GeneralMarkovGame`,
`BestResponseNash`, and `GeneralActionValueAndGap` (arbitrary measurable state space `S`, finite
player set `ι`, state-dependent compact metric Borel admissible action spaces `A i`, and
player-specific discounts `discount i < 1`) to formalize:

## Main results
- **`17.33` (Average-reward stochastic games):**
  - `average_reward_stochastic_game_poisson_nash`: Poisson / Blackwell bias-gain optimality
    characterization yielding exact `O(1/n)` finite-horizon Cesàro bounds and average-reward Nash
    equilibrium optimality against arbitrary admissible deviations on general measurable `S`.
  - `average_reward_vanishing_discount_limit`: vanishing-discount (Abelian) limit of discounted
    stationary Nash equilibria as `γ_k → 1⁻` under uniform normalized-value convergence.
- **`17.37` (Stochastic game approximation):**
  - `stochastic_game_approx_value_error_bound`: explicit simulation bound on
    `‖G₁.stationaryValue κ i - G₂.stationaryValue κ i‖` from uniform cost error `ε_c` and
    transition integral error `ε_P`.
  - `stochastic_game_approx_nash_transfer`: approximate Nash equilibrium transfer
    `G₂.playerNashGap μ₀ κ i ≤ G₁.playerNashGap μ₀ κ i + 2 * η` and explicit `(ε_c, ε_P)` bound.
- **`17.38` (Equilibrium perturbation and sensitivity):**
  - `equilibrium_perturbation_discount_sensitivity`: exact discount-factor Lipschitz bound
    `|γ₁ - γ₂| * C_i / ((1 - γ₁) * (1 - γ₂))` on stationary values of `GeneralMarkovGame`.
  - `equilibrium_perturbation_nash_gap_upper_hemi`: closedness / upper hemicontinuity of
    `ε_n`-Nash equilibria along converging perturbed games `G_n → G`.

Note: Reuses existing verified repository BibTeX keys `[maitra1996]`, `[shapley1953]`, and
`[fudenberg1991]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMarkovGame

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace S]
  [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]

/-! ### Part 1: Average-reward stochastic games (`17.33`) -/

section AverageReward

variable (G : GeneralMarkovGame ι S A)

/-- Single-coordinate replacement pushforward identity for finite product probability measures:
replacing coordinate `i` of `a ~ ∏_j μ_j` with an independent draw `a_i ~ ν` yields
`∏_j Function.update μ i ν j`. -/
private theorem map_update_prod_pi {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {B : ι' → Type*} [∀ j, MeasurableSpace (B j)]
    (μ : ∀ j, Measure (B j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : ι') (ν : Measure (B i)) [IsProbabilityMeasure ν] :
    (ν.prod (Measure.pi μ)).map (fun p : B i × (∀ j, B j) ↦ Function.update p.2 i p.1) =
      Measure.pi (Function.update μ i ν) := by
  have _ : ∀ j, IsProbabilityMeasure (Function.update μ i ν j) := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa only [Function.update_self] using (inferInstance : IsProbabilityMeasure ν)
    · simpa only [Function.update_of_ne hj] using (inferInstance : IsProbabilityMeasure (μ j))
  have hmeas : Measurable (fun p : B i × (∀ j, B j) ↦ Function.update p.2 i p.1) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases h : j = i
      · subst h; simpa only [Function.update_self] using measurable_fst
      · simpa only [Function.update_of_ne h] using
          (show Measurable fun p : B i × (∀ k, B k) ↦ p.2 j from
            (measurable_pi_apply j).comp measurable_snd)
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht)]
  have hpre : (fun p : B i × (∀ j, B j) ↦ Function.update p.2 i p.1) ⁻¹' Set.univ.pi t =
      t i ×ˢ Set.univ.pi (Function.update t i Set.univ) := by
    ext ⟨ai, a⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa only [Function.update_self] using h i, fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa only [Function.update_of_ne hj] using h j
    · rintro ⟨hi, hj⟩ j
      by_cases hji : j = i
      · subst hji; simpa only [Function.update_self] using hi
      · simpa only [Function.update_of_ne hji] using hj j
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : (∏ j : ι', μ j (Function.update t i Set.univ j)) =
      ∏ j ∈ Finset.univ.erase i, μ j (t j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self, measure_univ, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod, ← Finset.mul_prod_erase Finset.univ
    (fun j ↦ Function.update μ i ν j (t j)) (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Integrating against a product probability measure with player `i`'s factor replaced by `ν`
equals first updating coordinate `i` under `∏_j μ_j` and then integrating `a_i` against `ν`. -/
private theorem integral_pi_update_eq {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {B : ι' → Type*} [∀ j, MeasurableSpace (B j)]
    (μ : ∀ j, Measure (B j)) [∀ j, IsProbabilityMeasure (μ j)]
    (i : ι') (ν : Measure (B i)) [IsProbabilityMeasure ν]
    {f : (∀ j, B j) → ℝ} (hf : Integrable f (Measure.pi (Function.update μ i ν))) :
    ∫ a, f a ∂Measure.pi (Function.update μ i ν) =
      ∫ ai, (∫ a, f (Function.update a i ai) ∂Measure.pi μ) ∂ν := by
  have hmeas : Measurable (fun p : B i × (∀ j, B j) ↦ Function.update p.2 i p.1) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases h : j = i
      · subst h; simpa only [Function.update_self] using measurable_fst
      · simpa only [Function.update_of_ne h] using
          (show Measurable fun p : B i × (∀ k, B k) ↦ p.2 j from
            (measurable_pi_apply j).comp measurable_snd)
  rw [← map_update_prod_pi μ i ν] at hf ⊢
  rw [integral_map hmeas.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ (hf.comp_measurable hmeas)

/-- Bias-gain Poisson optimality equation for player `i` under stationary profile `κ`:
`g + h s = E_κ[c_i(s, a) + E_{s'}[h s']]` and `g + h s ≤ E_{κ_{-i}, a_i}[c_i + E_{s'}[h s']]`
for every admissible action `a_i ∈ G.admissible i s`. -/
def IsPoissonNashPair (κ : StationaryProfile ι S A) (g : ι → ℝ)
    (h : ι → BoundedMeasurable S) : Prop :=
  (∀ i s, κ.kernel i s (G.admissible i s) = 1) ∧
  (∀ i s, g i + h i s =
    ∫ a, (G.cost i s a + ∫ s', h i s' ∂G.transition (s, a)) ∂jointStationaryKernel κ s) ∧
  (∀ i s, ∀ ai ∈ G.admissible i s, g i + h i s ≤
    ∫ a, (G.cost i s (Function.update a i ai) +
      ∫ s', h i s' ∂G.transition (s, Function.update a i ai)) ∂jointStationaryKernel κ s)

/-- **Poisson / Blackwell bias-gain optimality for average-reward stochastic games (`17.33`,
[maitra1996]).**
On an arbitrary measurable state space `S` and state-dependent compact metric Borel action spaces
`A i`, let `(κ, g, h)` satisfy `G.IsPoissonNashPair κ g h` and let `μ₀` be any initial probability
measure on `S`. Working directly on `G`'s actual Ionescu–Tulcea trajectory measure via
`(G.playerMDP i).averageCost`:
1. **Exact finite-horizon Cesàro rate under `κ`:** For all `n ≥ 1`,
   `|(G.playerMDP i).averageCost (jointHistoryPolicy (stationaryHistoryProfile κ)) μ₀ n - g i| ≤
     2 * ‖h i‖ / n`, and hence the actual average cost converges to `g i`.
2. **Average-reward Nash optimality against all admissible unilateral full-history deviations:**
   For any Markov kernels `τ_init` and `τ_cont` of player `i` supported on `G.admissible i`,
   setting `π' := deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont`, we have
   `g i - 2 * ‖h i‖ / n ≤ (G.playerMDP i).averageCost (jointHistoryPolicy π') μ₀ n` for all
   `n ≥ 1`, hence `∀ ε > 0, ∀ᶠ n in atTop, g i - ε ≤ averageCost π' μ₀ n`.
3. **One-stage Poisson optimality at every state:** The bias-shifted action value under `κ` attains
   its minimum `g i + h i s` over all admissible actions `ai ∈ G.admissible i s`.
Adapted from [maitra1996] (differs from finite-state undiscounted stochastic games by proving
finite-horizon Cesàro convergence and unilateral full-history Nash resistance directly on Mathlib's
Ionescu–Tulcea trajectory measure over arbitrary measurable state spaces and compact metric Borel
action spaces). -/
@[main_result, cite maitra1996 "Chapter 5, average-reward Poisson optimality and Nash equilibrium"
  (relation := adapted)]
theorem average_reward_stochastic_game_poisson_nash
    (κ : StationaryProfile ι S A) (g : ι → ℝ) (h : ι → BoundedMeasurable S)
    (hpair : G.IsPoissonNashPair κ g h) (i : ι)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    let M := G.playerMDP i
    let πκ := jointHistoryPolicy (stationaryHistoryProfile κ)
    ((∀ n : ℕ, 1 ≤ n → |M.averageCost πκ μ₀ n - g i| ≤ 2 * ‖h i‖ / (n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ M.averageCost πκ μ₀ n) atTop (𝓝 (g i))) ∧
    (∀ (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
      (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
        (S := S) (A := ∀ j, A j) n × S) (A i))
      [∀ n, IsMarkovKernel (τ_cont n)],
      (∀ s, τ_init s (G.admissible i s) = 1) →
      (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
      let π' := jointHistoryPolicy (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont)
      (∀ n : ℕ, 1 ≤ n → g i - 2 * ‖h i‖ / (n : ℝ) ≤ M.averageCost π' μ₀ n) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, g i - ε ≤ M.averageCost π' μ₀ n)) ∧
    (∀ s, ∀ ai ∈ G.admissible i s,
      ∫ a, (G.cost i s a + ∫ s', h i s' ∂G.transition (s, a)) ∂jointStationaryKernel κ s ≤
        ∫ a, (G.cost i s (Function.update a i ai) +
          ∫ s', h i s' ∂G.transition (s, Function.update a i ai)) ∂jointStationaryKernel κ s) := by
  intro M πκ
  have hm_P : Measurable (fun p : S × (∀ j, A j) ↦ ∫ s', h i s' ∂G.transition p) :=
    (((h i).stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × (∀ j, A j)))).integral_kernel_prod_right'
      (κ := G.transition)).measurable
  let Q₁ : S × (∀ j, A j) → ℝ := fun p ↦ G.cost i p.1 p.2 + ∫ s', h i s' ∂G.transition p
  have hQ₁_meas : Measurable Q₁ := (G.measurable_cost i).add hm_P
  have hQ₁_bd : ∀ p, |Q₁ p| ≤ M.costBound + ‖h i‖ := fun p ↦
    (abs_add_le _ _).trans (add_le_add (M.abs_cost_le_costBound p.1 p.2)
      ((h i).abs_integral_le_norm (G.transition p)))
  have hQ₁_int_of (ν : Measure (S × (∀ j, A j))) [IsFiniteMeasure ν] : Integrable Q₁ ν :=
    Integrable.of_bound hQ₁_meas.aestronglyMeasurable (M.costBound + ‖h i‖)
      (Eventually.of_forall fun p ↦ by simpa only [Real.norm_eq_abs] using hQ₁_bd p)
  have hQ₁_slice_int (s : S) (ν : Measure (∀ j, A j)) [IsFiniteMeasure ν] :
      Integrable (fun a ↦ Q₁ (s, a)) ν :=
    Integrable.of_bound
      (hQ₁_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (M.costBound + ‖h i‖)
      (Eventually.of_forall fun a ↦ by simpa only [Real.norm_eq_abs] using hQ₁_bd (s, a))
  have hstage_next (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := ∀ j, A j))
      [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)] (n : ℕ) :
      ∫ ω, h i (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ ω, (∫ s', h i s' ∂G.transition (ω n)) ∂M.stateActionTrajectoryMeasure π μ₀ := by
    let Q := M.stateActionTrajectoryMeasure π μ₀
    have h1 : ∫ ω, h i (ω (n + 1)).1 ∂Q = ∫ s', h i s' ∂M.stateMarginal π μ₀ (n + 1) := by
      have hm : Measurable (fun ω : ℕ → S × (∀ j, A j) ↦ (ω (n + 1)).1) :=
        measurable_fst.comp (measurable_pi_apply (n + 1))
      rw [GeneralMDP.stateMarginal, integral_map hm.aemeasurable
        (h i).stronglyMeasurable.aestronglyMeasurable]
    have h2 : ∫ ω, (∫ s', h i s' ∂G.transition (ω n)) ∂Q =
        ∫ p, (∫ s', h i s' ∂G.transition p) ∂M.jointMarginal π μ₀ n := by
      rw [GeneralMDP.jointMarginal, integral_map (measurable_pi_apply n).aemeasurable
        hm_P.stronglyMeasurable.aestronglyMeasurable]
    rw [h1, h2, M.stateMarginal_succ]
    exact GeneralMDP.integral_bind_kernel M.transition (M.jointMarginal π μ₀ n)
      ((h i).integrable (M.transition ∘ₘ M.jointMarginal π μ₀ n))
  have hstep_split (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := ∀ j, A j))
      [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)] (n : ℕ) :
      ∫ ω, Q₁ (ω n) ∂M.stateActionTrajectoryMeasure π μ₀ =
        (∫ ω, M.cost (ω n).1 (ω n).2 ∂M.stateActionTrajectoryMeasure π μ₀) +
          ∫ ω, h i (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ₀ := by
    let Q := M.stateActionTrajectoryMeasure π μ₀
    have hc_int : Integrable (fun ω : ℕ → S × (∀ j, A j) ↦ M.cost (ω n).1 (ω n).2) Q :=
      Integrable.of_bound
        (M.measurable_cost.comp (measurable_pi_apply n)).aestronglyMeasurable
        M.costBound (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound (ω n).1 (ω n).2)
    have hP_int : Integrable (fun ω : ℕ → S × (∀ j, A j) ↦ ∫ s', h i s' ∂G.transition (ω n)) Q :=
      Integrable.of_bound (hm_P.comp (measurable_pi_apply n)).aestronglyMeasurable ‖h i‖
        (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using (h i).abs_integral_le_norm (G.transition (ω n)))
    change ∫ ω, (M.cost (ω n).1 (ω n).2 + ∫ s', h i s' ∂G.transition (ω n)) ∂Q = _
    rw [integral_add hc_int hP_int, hstage_next π n]
  have hh_bd (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := ∀ j, A j))
      [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)] (n : ℕ) :
      |∫ ω, h i (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀| ≤ ‖h i‖ := by
    let Q := M.stateActionTrajectoryMeasure π μ₀
    have hh_int : Integrable (fun ω : ℕ → S × (∀ j, A j) ↦ h i (ω n).1) Q :=
      Integrable.of_bound
        ((h i).measurable.comp (measurable_fst.comp (measurable_pi_apply n))).aestronglyMeasurable
        ‖h i‖ (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using (h i).abs_apply_le_norm (ω n).1)
    calc |∫ ω, h i (ω n).1 ∂Q| = ‖∫ ω, h i (ω n).1 ∂Q‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖h i (ω n).1‖ ∂Q := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ‖h i‖ ∂Q := integral_mono hh_int.norm (integrable_const _) fun ω ↦
          Real.norm_eq_abs _ ▸ (h i).abs_apply_le_norm (ω n).1
      _ = ‖h i‖ := by simp
  have hh_state_int (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := ∀ j, A j))
      [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)] (n : ℕ) :
      ∫ ω, h i (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ s, h i s ∂M.stateMarginal π μ₀ n := by
    have hm : Measurable (fun ω : ℕ → S × (∀ j, A j) ↦ (ω n).1) :=
      measurable_fst.comp (measurable_pi_apply n)
    rw [GeneralMDP.stateMarginal, integral_map hm.aemeasurable
      (h i).stronglyMeasurable.aestronglyMeasurable]
  have hQ₁_joint_int (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := ∀ j, A j))
      [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)] (n : ℕ) :
      ∫ ω, Q₁ (ω n) ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ p, Q₁ p ∂M.jointMarginal π μ₀ n := by
    rw [GeneralMDP.jointMarginal, integral_map (measurable_pi_apply n).aemeasurable
      hQ₁_meas.aestronglyMeasurable]
  have hzero : Tendsto (fun n : ℕ ↦ 2 * ‖h i‖ / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv, one_mul] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * ‖h i‖)
  refine ⟨?_, ?_, fun s ai hai ↦ ?_⟩
  · -- Part 1: exact Cesàro equality under `stationaryHistoryProfile κ`
    have hjm_stat (n : ℕ) :
        M.jointMarginal πκ μ₀ n = M.stateMarginal πκ μ₀ n ⊗ₘ jointStationaryKernel κ := by
      cases n with
      | zero =>
        rw [M.jointMarginal_zero, M.stateMarginal_zero,
          ControlledMarkovProcess.initialStateActionLaw]
        rfl
      | succ n =>
        rw [M.jointMarginal_succ, M.stateMarginal_succ]
        ext E hE
        rw [Measure.bind_apply hE (M.stateActionTransition πκ n).aemeasurable,
          Measure.compProd_apply hE]
        have hRHS :
            ∫⁻ s, jointStationaryKernel κ s (Prod.mk s ⁻¹' E)
                ∂(M.transition ∘ₘ M.jointMarginal πκ μ₀ n) =
              ∫⁻ p, ∫⁻ s, jointStationaryKernel κ s (Prod.mk s ⁻¹' E) ∂M.transition p
                ∂M.jointMarginal πκ μ₀ n :=
          Measure.lintegral_bind M.transition.aemeasurable
            (Kernel.measurable_kernel_prodMk_left hE).aemeasurable
        rw [hRHS, GeneralMDP.jointMarginal,
          lintegral_map (Kernel.measurable_kernel_prodMk_left hE |>.lintegral_kernel)
            (measurable_pi_apply n),
          lintegral_map (M.stateActionTransition πκ n |>.measurable_coe hE)
            (Preorder.measurable_frestrictLe n)]
        refine lintegral_congr fun ω ↦ ?_
        rw [ControlledMarkovProcess.stateActionTransition, Kernel.compProd_apply hE,
          ControlledMarkovProcess.stateActionStateTransition_apply]
        refine lintegral_congr fun b ↦ ?_
        change (Measure.pi fun j ↦ (κ.kernel j).comap Prod.snd measurable_snd
          (Preorder.frestrictLe n ω, b)) (Prod.mk b ⁻¹' E) = _
        simp only [Kernel.comap_apply]; rfl
    have hstep_eq (n : ℕ) :
        g i + ∫ ω, h i (ω n).1 ∂M.stateActionTrajectoryMeasure πκ μ₀ =
          (∫ ω, M.cost (ω n).1 (ω n).2 ∂M.stateActionTrajectoryMeasure πκ μ₀) +
            ∫ ω, h i (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure πκ μ₀ := by
      rw [← hstep_split πκ n, hh_state_int πκ n, hQ₁_joint_int πκ n, hjm_stat n]
      rw [Measure.integral_compProd (hQ₁_int_of
        (M.stateMarginal πκ μ₀ n ⊗ₘ jointStationaryKernel κ))]
      calc g i + ∫ s, h i s ∂M.stateMarginal πκ μ₀ n
          = ∫ s, (g i + h i s) ∂M.stateMarginal πκ μ₀ n := by
              rw [integral_add (integrable_const (g i)) ((h i).integrable _)]; simp
        _ = ∫ s, (∫ a, Q₁ (s, a) ∂jointStationaryKernel κ s) ∂M.stateMarginal πκ μ₀ n :=
              integral_congr_ae (Eventually.of_forall fun s ↦ hpair.2.1 i s)
    have htel (n : ℕ) :
        (∑ k ∈ Finset.range n,
          ∫ ω, M.cost (ω k).1 (ω k).2 ∂M.stateActionTrajectoryMeasure πκ μ₀) - (n : ℝ) * g i =
          (∫ ω, h i (ω 0).1 ∂M.stateActionTrajectoryMeasure πκ μ₀) -
            (∫ ω, h i (ω n).1 ∂M.stateActionTrajectoryMeasure πκ μ₀) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ]; push_cast; linarith [hstep_eq n]
    have hrate : ∀ n : ℕ, 1 ≤ n → |M.averageCost πκ μ₀ n - g i| ≤ 2 * ‖h i‖ / (n : ℝ) := by
      intro n hn
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have heq : M.averageCost πκ μ₀ n - g i =
          ((∫ ω, h i (ω 0).1 ∂M.stateActionTrajectoryMeasure πκ μ₀) -
            (∫ ω, h i (ω n).1 ∂M.stateActionTrajectoryMeasure πκ μ₀)) / (n : ℝ) := by
        unfold GeneralMDP.averageCost
        have ht := htel n
        field_simp [hpos.ne']; linarith
      rw [heq, abs_div, abs_of_pos hpos]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      calc |(∫ ω, h i (ω 0).1 ∂M.stateActionTrajectoryMeasure πκ μ₀) -
              (∫ ω, h i (ω n).1 ∂M.stateActionTrajectoryMeasure πκ μ₀)|
          ≤ |∫ ω, h i (ω 0).1 ∂M.stateActionTrajectoryMeasure πκ μ₀| +
            |∫ ω, h i (ω n).1 ∂M.stateActionTrajectoryMeasure πκ μ₀| := abs_sub _ _
        _ ≤ ‖h i‖ + ‖h i‖ := add_le_add (hh_bd πκ 0) (hh_bd πκ n)
        _ = 2 * ‖h i‖ := by ring
    refine ⟨hrate, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa only [Real.norm_eq_abs] using hrate n hn
  · -- Part 2: average-reward Nash optimality against all admissible unilateral deviations
    intro τ_init _ τ_cont _ hτ_init hτ_cont π'
    have hdev_ineq (s : S) (ν : Measure (A i)) [IsProbabilityMeasure ν]
        (hν : ν (G.admissible i s) = 1) :
        g i + h i s ≤ ∫ a, Q₁ (s, a) ∂Measure.pi (Function.update (fun j ↦ κ.kernel j s) i ν) := by
      have _ : ∀ j, IsProbabilityMeasure (Function.update (fun j ↦ κ.kernel j s) i ν j) :=
        fun j ↦ by
          by_cases hj : j = i
          · subst hj; simpa only [Function.update_self] using
              (inferInstance : IsProbabilityMeasure ν)
          · simpa only [Function.update_of_ne hj] using
              (inferInstance : IsProbabilityMeasure (κ.kernel j s))
      have hint_pi := hQ₁_slice_int s (Measure.pi (Function.update (fun j ↦ κ.kernel j s) i ν))
      rw [integral_pi_update_eq (fun j ↦ κ.kernel j s) i ν hint_pi]
      have hae : ∀ᵐ ai ∂ν, ai ∈ G.admissible i s := by
        rw [ae_iff, show {ai | ai ∉ G.admissible i s} = (G.admissible i s)ᶜ from rfl,
          measure_compl (G.isCompact_admissible i s).isClosed.measurableSet (measure_ne_top _ _),
          hν, measure_univ, tsub_self]
      have hinner_int : Integrable
          (fun ai ↦ ∫ a, Q₁ (s, Function.update a i ai) ∂jointStationaryKernel κ s) ν := by
        have hmeas_upd : Measurable (fun p : A i × (∀ j, A j) ↦ Function.update p.2 i p.1) :=
          measurable_pi_iff.mpr fun j ↦ by
            by_cases hj : j = i
            · subst hj; simpa only [Function.update_self] using measurable_fst
            · simpa only [Function.update_of_ne hj] using
                (show Measurable fun p : A i × (∀ k, A k) ↦ p.2 j from
                  (measurable_pi_apply j).comp measurable_snd)
        have hm_in : Measurable (fun ai ↦ ∫ a, Q₁ (s, Function.update a i ai)
            ∂jointStationaryKernel κ s) :=
          (StronglyMeasurable.integral_prod_right
            (f := fun ai a ↦ Q₁ (s, Function.update a i ai))
            (hQ₁_meas.comp (measurable_const.prodMk hmeas_upd)).stronglyMeasurable).measurable
        refine Integrable.of_bound hm_in.aestronglyMeasurable (M.costBound + ‖h i‖)
          (Eventually.of_forall fun ai ↦ ?_)
        calc ‖∫ a, Q₁ (s, Function.update a i ai) ∂jointStationaryKernel κ s‖
            ≤ ∫ a, ‖Q₁ (s, Function.update a i ai)‖ ∂jointStationaryKernel κ s :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _, (M.costBound + ‖h i‖) ∂jointStationaryKernel κ s :=
              integral_mono (hQ₁_slice_int s _ |>.comp_measurable (measurable_pi_iff.mpr fun j ↦ by
                by_cases hj : j = i
                · subst hj; simpa only [Function.update_self] using measurable_const
                · simpa only [Function.update_of_ne hj] using measurable_pi_apply j)).norm
                (integrable_const _) fun a ↦ Real.norm_eq_abs _ ▸ hQ₁_bd _
          _ = M.costBound + ‖h i‖ := by simp
      calc g i + h i s = ∫ _ai, (g i + h i s) ∂ν := by simp
        _ ≤ ∫ ai, (∫ a, Q₁ (s, Function.update a i ai) ∂jointStationaryKernel κ s) ∂ν :=
            integral_mono_ae (integrable_const _) hinner_int
              (by filter_upwards [hae] with ai hai; exact hpair.2.2 i s ai hai)
    have hstep_le (n : ℕ) :
        g i + ∫ ω, h i (ω n).1 ∂M.stateActionTrajectoryMeasure π' μ₀ ≤
          (∫ ω, M.cost (ω n).1 (ω n).2 ∂M.stateActionTrajectoryMeasure π' μ₀) +
            ∫ ω, h i (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π' μ₀ := by
      rw [← hstep_split π' n, hh_state_int π' n, hQ₁_joint_int π' n]
      cases n with
      | zero =>
        rw [M.jointMarginal_zero, M.stateMarginal_zero]
        let K_init := kernelPi (deviateHistory
          (stationaryHistoryProfile κ) i τ_init τ_cont).initial
        change g i + ∫ s, h i s ∂μ₀ ≤ ∫ p, Q₁ p ∂(μ₀ ⊗ₘ K_init)
        rw [Measure.integral_compProd (hQ₁_int_of (μ₀ ⊗ₘ K_init))]
        calc g i + ∫ s, h i s ∂μ₀ = ∫ s, (g i + h i s) ∂μ₀ := by
              rw [integral_add (integrable_const _) ((h i).integrable _)]; simp
          _ ≤ ∫ s, (∫ a, Q₁ (s, a) ∂K_init s) ∂μ₀ := by
              refine integral_mono ((integrable_const _).add ((h i).integrable _)) ?_ fun s ↦ ?_
              · have hm : Measurable (fun s ↦ ∫ a, Q₁ (s, a) ∂K_init s) :=
                  (hQ₁_meas.stronglyMeasurable.integral_kernel_prod_right').measurable
                refine Integrable.of_bound hm.aestronglyMeasurable (M.costBound + ‖h i‖)
                  (Eventually.of_forall fun s ↦ ?_)
                calc ‖∫ a, Q₁ (s, a) ∂K_init s‖
                    ≤ ∫ a, ‖Q₁ (s, a)‖ ∂K_init s := norm_integral_le_integral_norm _
                  _ ≤ ∫ _, (M.costBound + ‖h i‖) ∂K_init s :=
                      integral_mono (hQ₁_slice_int s _).norm (integrable_const _)
                        fun a ↦ Real.norm_eq_abs _ ▸ hQ₁_bd _
                  _ = M.costBound + ‖h i‖ := by simp
              · change g i + h i s ≤ ∫ a, Q₁ (s, a) ∂Measure.pi
                  (fun j ↦ (deviateHistory
                    (stationaryHistoryProfile κ) i τ_init τ_cont).initial j s)
                have hupd : (fun j ↦ (deviateHistory
                    (stationaryHistoryProfile κ) i τ_init τ_cont).initial j s) =
                    Function.update (fun j ↦ κ.kernel j s) i (τ_init s) := by
                  ext j; dsimp only [deviateHistory, stationaryHistoryProfile]
                  split_ifs with hj
                  · subst hj; simp
                  · rw [Function.update_of_ne hj]
                rw [hupd]; exact hdev_ineq s (τ_init s) (hτ_init s)
      | succ n =>
        let μ_hist := (M.stateActionTrajectoryMeasure π' μ₀).map (Preorder.frestrictLe n)
        let K_next := M.stateActionStateTransition n
        let K_act := kernelPi
          ((deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont).continuation n)
        have hst_eq : M.stateMarginal π' μ₀ (n + 1) = K_next ∘ₘ μ_hist := by
          rw [M.stateMarginal_succ]
          ext E hE
          rw [Measure.bind_apply hE M.transition.aemeasurable,
            Measure.bind_apply hE K_next.aemeasurable,
            GeneralMDP.jointMarginal,
            lintegral_map (M.transition.measurable_coe hE) (measurable_pi_apply n),
            lintegral_map (K_next.measurable_coe hE) (Preorder.measurable_frestrictLe n)]
          exact lintegral_congr fun ω ↦ by
            rw [ControlledMarkovProcess.stateActionStateTransition_apply]; rfl
        let μ_hs := μ_hist ⊗ₘ K_next
        have hjm_eq : M.jointMarginal π' μ₀ (n + 1) =
            (μ_hs ⊗ₘ K_act).map fun p ↦ (p.1.2, p.2) := by
          rw [M.jointMarginal_succ]
          ext E hE
          have hmf : Measurable (fun p : (ControlledMarkovProcess.StateActionHistory
              (S := S) (A := ∀ j, A j) n × S) × (∀ j, A j) ↦ (p.1.2, p.2)) := by fun_prop
          rw [Measure.bind_apply hE (M.stateActionTransition π' n).aemeasurable,
            Measure.map_apply hmf hE, Measure.compProd_apply (hmf hE),
            Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hmf hE))]
          refine lintegral_congr fun hist ↦ ?_
          rw [ControlledMarkovProcess.stateActionTransition, Kernel.compProd_apply hE]
          rfl
        have hmf_pair : Measurable (fun p : (ControlledMarkovProcess.StateActionHistory
            (S := S) (A := ∀ j, A j) n × S) × (∀ j, A j) ↦ (p.1.2, p.2)) := by fun_prop
        have hsm_hs : M.stateMarginal π' μ₀ (n + 1) = μ_hs.map Prod.snd := by
          rw [hst_eq]
          ext E hE
          rw [Measure.bind_apply hE K_next.aemeasurable,
            Measure.map_apply measurable_snd hE,
            Measure.compProd_apply (measurable_snd hE)]
          rfl
        have hcomp_int : Integrable
            (fun p : (ControlledMarkovProcess.StateActionHistory
              (S := S) (A := ∀ j, A j) n × S) × (∀ j, A j) ↦ Q₁ (p.1.2, p.2)) (μ_hs ⊗ₘ K_act) :=
          Integrable.of_bound (hQ₁_meas.comp hmf_pair).aestronglyMeasurable
            (M.costBound + ‖h i‖)
            (Eventually.of_forall fun p ↦ by
              simpa only [Real.norm_eq_abs] using hQ₁_bd (p.1.2, p.2))
        rw [hsm_hs, integral_map measurable_snd.aemeasurable
          (h i).stronglyMeasurable.aestronglyMeasurable,
          hjm_eq, integral_map hmf_pair.aemeasurable hQ₁_meas.aestronglyMeasurable,
          Measure.integral_compProd hcomp_int]
        have hh_hs_int : Integrable
            (fun hs : ControlledMarkovProcess.StateActionHistory
              (S := S) (A := ∀ j, A j) n × S ↦ h i hs.2) μ_hs :=
          Integrable.of_bound
            ((h i).measurable.comp measurable_snd).aestronglyMeasurable ‖h i‖
            (Eventually.of_forall fun hs ↦ Real.norm_eq_abs _ ▸ (h i).abs_apply_le_norm hs.2)
        calc g i + ∫ hs, h i hs.2 ∂μ_hs
            = ∫ hs, (g i + h i hs.2) ∂μ_hs := by
              rw [integral_add (integrable_const _) hh_hs_int]; simp
          _ ≤ ∫ hs, (∫ a, Q₁ (hs.2, a) ∂K_act hs) ∂μ_hs := by
              refine integral_mono ((integrable_const _).add hh_hs_int) ?_ fun hs ↦ ?_
              · have hm : Measurable (fun hs ↦ ∫ a, Q₁ (hs.2, a) ∂K_act hs) :=
                  (StronglyMeasurable.integral_kernel_prod_right'
                    (f := fun p : (ControlledMarkovProcess.StateActionHistory
                      (S := S) (A := ∀ j, A j) n × S) × (∀ j, A j) ↦ Q₁ (p.1.2, p.2))
                    (κ := K_act) (hQ₁_meas.comp hmf_pair).stronglyMeasurable).measurable
                refine Integrable.of_bound hm.aestronglyMeasurable (M.costBound + ‖h i‖)
                  (Eventually.of_forall fun hs ↦ ?_)
                calc ‖∫ a, Q₁ (hs.2, a) ∂K_act hs‖
                    ≤ ∫ a, ‖Q₁ (hs.2, a)‖ ∂K_act hs := norm_integral_le_integral_norm _
                  _ ≤ ∫ _, (M.costBound + ‖h i‖) ∂K_act hs :=
                      integral_mono (hQ₁_slice_int hs.2 _).norm (integrable_const _)
                        fun a ↦ Real.norm_eq_abs _ ▸ hQ₁_bd _
                  _ = M.costBound + ‖h i‖ := by simp
              · change g i + h i hs.2 ≤ ∫ a, Q₁ (hs.2, a) ∂Measure.pi
                  (fun j ↦ (deviateHistory
                    (stationaryHistoryProfile κ) i τ_init τ_cont).continuation n j hs)
                have hupd : (fun j ↦ (deviateHistory
                    (stationaryHistoryProfile κ) i τ_init τ_cont).continuation n j hs) =
                    Function.update (fun j ↦ κ.kernel j hs.2) i (τ_cont n hs) := by
                  ext j; dsimp only [deviateHistory, stationaryHistoryProfile]
                  split_ifs with hj
                  · subst hj; simp
                  · rw [Function.update_of_ne hj, Kernel.comap_apply]
                rw [hupd]; exact hdev_ineq hs.2 (τ_cont n hs) (hτ_cont n hs)
    have htel_le (n : ℕ) :
        (n : ℝ) * g i + ((∫ ω, h i (ω 0).1 ∂M.stateActionTrajectoryMeasure π' μ₀) -
          (∫ ω, h i (ω n).1 ∂M.stateActionTrajectoryMeasure π' μ₀)) ≤
          ∑ k ∈ Finset.range n,
            ∫ ω, M.cost (ω k).1 (ω k).2 ∂M.stateActionTrajectoryMeasure π' μ₀ := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ]; push_cast; linarith [hstep_le n]
    have hrate : ∀ n : ℕ, 1 ≤ n → g i - 2 * ‖h i‖ / (n : ℝ) ≤ M.averageCost π' μ₀ n := by
      intro n hn
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsub : -(2 * ‖h i‖) ≤ (∫ ω, h i (ω 0).1 ∂M.stateActionTrajectoryMeasure π' μ₀) -
          (∫ ω, h i (ω n).1 ∂M.stateActionTrajectoryMeasure π' μ₀) := by
        linarith [(abs_le.mp (hh_bd π' 0)).1, (abs_le.mp (hh_bd π' n)).2]
      have hsum' : (n : ℝ) * g i - 2 * ‖h i‖ ≤
          ∑ k ∈ Finset.range n,
            ∫ ω, M.cost (ω k).1 (ω k).2 ∂M.stateActionTrajectoryMeasure π' μ₀ := by
        linarith [htel_le n]
      have hmul := mul_le_mul_of_nonneg_left hsum' (inv_nonneg.mpr hpos.le)
      have hlhs : (n : ℝ)⁻¹ * ((n : ℝ) * g i - 2 * ‖h i‖) = g i - 2 * ‖h i‖ / (n : ℝ) := by
        field_simp [hpos.ne']
      unfold GeneralMDP.averageCost; linarith
    refine ⟨hrate, fun ε hε ↦ ?_⟩
    filter_upwards [eventually_ge_atTop 1, hzero.eventually (gt_mem_nhds hε)] with n hn hlt
    linarith [hrate n hn]
  · rw [← hpair.2.1 i s]; exact hpair.2.2 i s ai hai

/-- **Vanishing-discount (Abelian) limit for discounted stochastic game equilibria (`17.33`,
[maitra1996]).**
Let `γ_seq : ℕ → ℝ` satisfy `0 ≤ γ_seq k < 1` with `γ_seq k → 1`, and let `V_eq : ℕ → S → ℝ` be
discounted equilibrium values for player `i` at discount `γ_seq k` such that:
1. Uniform bounded relative values: `∃ M, ∀ k s, |V_eq k s - V_eq k s₀| ≤ M`.
2. Gain convergence at reference state `s₀`: `(1 - γ_seq k) * V_eq k s₀ → g`.
Then:
- `(1 - γ_seq k) * V_eq k s → g` **uniformly in `s ∈ S`**.
- For any initial probability measure `μ₀`, the normalized discounted return satisfies
  `(1 - γ_seq k) * ∫ s, V_eq k s ∂μ₀ → g`.
- For any deviation value sequence `V_dev` satisfying `V_eq k s ≤ V_dev k s`,
  `∀ ε > 0, ∀ᶠ k in atTop, g - ε ≤ (1 - γ_seq k) * V_dev k s`.
Adapted from [maitra1996] (differs from finite-state vanishing-discount theorems by proving uniform
gain convergence over arbitrary measurable state spaces `S`). -/
@[main_result, cite maitra1996 "Chapter 5, vanishing-discount Abelian limit for stochastic games"
  (relation := adapted)]
theorem average_reward_vanishing_discount_limit
    (γ_seq : ℕ → ℝ) (hγ_lt : ∀ k, γ_seq k < 1) (hγ_lim : Tendsto γ_seq atTop (𝓝 1))
    (V_eq : ℕ → S → ℝ) (s₀ : S) (g : ℝ) {M : ℝ}
    (hrel : ∀ k s, |V_eq k s - V_eq k s₀| ≤ M)
    (hg : Tendsto (fun k ↦ (1 - γ_seq k) * V_eq k s₀) atTop (𝓝 g)) :
    (∀ k s, |(1 - γ_seq k) * V_eq k s - (1 - γ_seq k) * V_eq k s₀| ≤ (1 - γ_seq k) * M) ∧
    (∀ s, Tendsto (fun k ↦ (1 - γ_seq k) * V_eq k s) atTop (𝓝 g)) ∧
    (∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
      (∀ k, Integrable (V_eq k) μ₀) →
      Tendsto (fun k ↦ (1 - γ_seq k) * ∫ s, V_eq k s ∂μ₀) atTop (𝓝 g)) ∧
    (∀ (V_dev : ℕ → S → ℝ) (s : S), (∀ k, V_eq k s ≤ V_dev k s) →
      ∀ ε > 0, ∀ᶠ k in atTop, g - ε ≤ (1 - γ_seq k) * V_dev k s) := by
  have h1mγ_zero : Tendsto (fun k ↦ (1 - γ_seq k) * M) atTop (𝓝 0) := by
    simpa only [sub_self, zero_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hγ_lim).mul_const M
  have hunif : ∀ k s,
      |(1 - γ_seq k) * V_eq k s - (1 - γ_seq k) * V_eq k s₀| ≤ (1 - γ_seq k) * M := fun k s ↦ by
    have hpos : 0 ≤ 1 - γ_seq k := sub_nonneg.mpr (hγ_lt k).le
    rw [← mul_sub, abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (hrel k s) hpos
  have hpt : ∀ s, Tendsto (fun k ↦ (1 - γ_seq k) * V_eq k s) atTop (𝓝 g) := fun s ↦ by
    have hdiff : Tendsto (fun k ↦ (1 - γ_seq k) * V_eq k s - (1 - γ_seq k) * V_eq k s₀)
        atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h1mγ_zero
      simpa only [sub_zero, Real.norm_eq_abs] using hunif k s
    simpa only [sub_add_cancel, zero_add] using hdiff.add hg
  have hint_lim : ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
      (∀ k, Integrable (V_eq k) μ₀) →
      Tendsto (fun k ↦ (1 - γ_seq k) * ∫ s, V_eq k s ∂μ₀) atTop (𝓝 g) := fun μ₀ _ hint ↦ by
    have hdiff : Tendsto (fun k ↦ (1 - γ_seq k) * ∫ s, V_eq k s ∂μ₀ -
        (1 - γ_seq k) * V_eq k s₀) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h1mγ_zero
      rw [sub_zero, Real.norm_eq_abs]
      have hpos : 0 ≤ 1 - γ_seq k := sub_nonneg.mpr (hγ_lt k).le
      have heq : (1 - γ_seq k) * ∫ s, V_eq k s ∂μ₀ - (1 - γ_seq k) * V_eq k s₀ =
          (1 - γ_seq k) * ∫ s, (V_eq k s - V_eq k s₀) ∂μ₀ := by
        rw [integral_sub (hint k) (integrable_const _)]
        simp [mul_sub]
      rw [heq, abs_mul, abs_of_nonneg hpos]
      refine mul_le_mul_of_nonneg_left ?_ hpos
      calc |∫ s, (V_eq k s - V_eq k s₀) ∂μ₀|
          = ‖∫ s, (V_eq k s - V_eq k s₀) ∂μ₀‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s, ‖V_eq k s - V_eq k s₀‖ ∂μ₀ := norm_integral_le_integral_norm _
        _ ≤ ∫ _, M ∂μ₀ := integral_mono ((hint k).sub (integrable_const _)).norm
            (integrable_const _) fun s ↦ Real.norm_eq_abs _ ▸ hrel k s
        _ = M := by simp
    simpa only [sub_add_cancel, zero_add] using hdiff.add hg
  refine ⟨hunif, hpt, hint_lim, fun V_dev s hle ε hε ↦ ?_⟩
  filter_upwards [(hpt s).eventually (lt_mem_nhds (by linarith : g - ε < g))] with k hk
  have hpos : 0 ≤ 1 - γ_seq k := sub_nonneg.mpr (hγ_lt k).le
  linarith [mul_le_mul_of_nonneg_left (hle k) hpos]

end AverageReward

/-! ### Part 2: Stochastic game approximation (`17.37`) -/

section Approximation

/-- Uniform stationary value bound for any `GeneralMarkovGame`:
`‖G.stationaryValue κ i‖ ≤ (G.playerMDP i).costBound / (1 - G.discount i)`. -/
theorem norm_stationaryValue_le (G : GeneralMarkovGame ι S A)
    (κ : StationaryProfile ι S A) (i : ι) :
    ‖G.stationaryValue κ i‖ ≤ (G.playerMDP i).costBound / (1 - (G.discount i : ℝ)) := by
  have h1mγ : 0 < 1 - (G.discount i : ℝ) := sub_pos.mpr (G.discount_lt_one i)
  have hfix := G.stationaryValue_fixed κ i
  have hnorm_le : ‖G.stationaryValue κ i‖ ≤
      (G.playerMDP i).costBound + (G.discount i : ℝ) * ‖G.stationaryValue κ i‖ := by
    refine (BoundedMeasurable.norm_le_iff
      (add_nonneg (G.playerMDP i).costBound_nonneg
        (mul_nonneg (G.discount i).coe_nonneg (norm_nonneg _)))).mpr fun s ↦ ?_
    rw [← congrFun (congrArg DFunLike.coe hfix) s]
    have hi : Integrable (fun a ↦ (G.playerMDP i).actionValue (G.stationaryValue κ i) s a)
        (jointStationaryKernel κ s) :=
      (G.stagePayoffCont i (G.stationaryValue κ i) s).continuous
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc |∫ a, (G.playerMDP i).actionValue (G.stationaryValue κ i) s a ∂jointStationaryKernel κ s|
        = ‖∫ a, (G.playerMDP i).actionValue (G.stationaryValue κ i) s a
            ∂jointStationaryKernel κ s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ a, ‖(G.playerMDP i).actionValue (G.stationaryValue κ i) s a‖
            ∂jointStationaryKernel κ s := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖G.stationaryValue κ i‖)
            ∂jointStationaryKernel κ s :=
          integral_mono hi.norm (integrable_const _) fun a ↦
            Real.norm_eq_abs _ ▸ (G.playerMDP i).abs_actionValue_le _ s a
      _ = (G.playerMDP i).costBound + (G.discount i : ℝ) * ‖G.stationaryValue κ i‖ := by simp
  rw [le_div_iff₀ h1mγ]; linarith

/-- **Stochastic game simulation and value-approximation bound (`17.37`, [shapley1953]).**
Let `G₁, G₂ : GeneralMarkovGame ι S A` share the same discount factor for player `i`
(`G₁.discount i = G₂.discount i`) and satisfy uniform stage-cost error
`|G₁.cost i s a - G₂.cost i s a| ≤ ε_c` and transition integral error
`|∫ s', v s' ∂G₁.transition (s, a) - ∫ s', v s' ∂G₂.transition (s, a)| ≤ ε_P * ‖v‖` for all
bounded measurable `v : BoundedMeasurable S`. Then for every stationary profile `κ`:
`‖G₁.stationaryValue κ i - G₂.stationaryValue κ i‖ ≤
  (ε_c + γ_i * ε_P * ((G₂.playerMDP i).costBound / (1 - γ_i))) / (1 - γ_i)`.
Adapted from [shapley1953] (differs from finite-state simulation lemmas by establishing the exact
sup-norm value error bound on arbitrary measurable state spaces and compact metric Borel action
spaces). -/
@[main_result, cite shapley1953 "Simulation error bound for discounted stochastic games"
  (relation := adapted)]
theorem stochastic_game_approx_value_error_bound
    (G₁ G₂ : GeneralMarkovGame ι S A) (i : ι) (hγ : G₁.discount i = G₂.discount i)
    {ε_c ε_P : ℝ} (hεc : 0 ≤ ε_c) (hεP : 0 ≤ ε_P)
    (hcost : ∀ s a, |G₁.cost i s a - G₂.cost i s a| ≤ ε_c)
    (htrans : ∀ (v : BoundedMeasurable S) s a,
      |(∫ s', v s' ∂G₁.transition (s, a)) - (∫ s', v s' ∂G₂.transition (s, a))| ≤
        ε_P * ‖v‖)
    (κ : StationaryProfile ι S A) :
    ‖G₁.stationaryValue κ i - G₂.stationaryValue κ i‖ ≤
      (ε_c + (G₁.discount i : ℝ) * ε_P *
        ((G₂.playerMDP i).costBound / (1 - (G₁.discount i : ℝ)))) /
        (1 - (G₁.discount i : ℝ)) := by
  let v₁ := G₁.stationaryValue κ i
  let v₂ := G₂.stationaryValue κ i
  set γ : ℝ := (G₁.discount i : ℝ)
  have h1mγ : 0 < 1 - γ := sub_pos.mpr (G₁.discount_lt_one i)
  have hγ_nn : 0 ≤ γ := (G₁.discount i).coe_nonneg
  have hv₂_bd : ‖v₂‖ ≤ (G₂.playerMDP i).costBound / (1 - γ) := by
    have := G₂.norm_stationaryValue_le κ i; rwa [← hγ] at this
  have hres : ‖G₁.playerEvalOperator κ i v₂ - v₂‖ ≤ ε_c + γ * ε_P * ‖v₂‖ := by
    refine (BoundedMeasurable.norm_le_iff
      (add_nonneg hεc (mul_nonneg (mul_nonneg hγ_nn hεP) (norm_nonneg v₂)))).mpr fun s ↦ ?_
    have hfix₂ : G₂.playerEvalOperator κ i v₂ s = v₂ s :=
      congrFun (congrArg DFunLike.coe (G₂.stationaryValue_fixed κ i)) s
    rw [show (G₁.playerEvalOperator κ i v₂ - v₂) s =
        G₁.playerEvalOperator κ i v₂ s - G₂.playerEvalOperator κ i v₂ s by
      change G₁.playerEvalOperator κ i v₂ s - v₂ s = _; rw [hfix₂]]
    have hi₁ : Integrable (fun a ↦ (G₁.playerMDP i).actionValue v₂ s a)
        (jointStationaryKernel κ s) :=
      (G₁.stagePayoffCont i v₂ s).continuous
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi₂ : Integrable (fun a ↦ (G₂.playerMDP i).actionValue v₂ s a)
        (jointStationaryKernel κ s) :=
      (G₂.stagePayoffCont i v₂ s).continuous
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change |(∫ a, _ ∂jointStationaryKernel κ s) - (∫ a, _ ∂jointStationaryKernel κ s)| ≤ _
    rw [← integral_sub hi₁ hi₂]
    calc |∫ a, _ ∂jointStationaryKernel κ s| = ‖∫ a, _ ∂jointStationaryKernel κ s‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ a, ‖(G₁.playerMDP i).actionValue v₂ s a - (G₂.playerMDP i).actionValue v₂ s a‖
            ∂jointStationaryKernel κ s := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (ε_c + γ * ε_P * ‖v₂‖) ∂jointStationaryKernel κ s :=
          integral_mono (hi₁.sub hi₂).norm (integrable_const _) fun a ↦ by
            rw [Real.norm_eq_abs]
            change |(G₁.cost i s a + γ * ∫ s', v₂ s' ∂G₁.transition (s, a)) -
              (G₂.cost i s a + (G₂.discount i : ℝ) * ∫ s', v₂ s' ∂G₂.transition (s, a))| ≤ _
            rw [← hγ]
            have hsp : (G₁.cost i s a + γ * ∫ s', v₂ s' ∂G₁.transition (s, a)) -
                (G₂.cost i s a + γ * ∫ s', v₂ s' ∂G₂.transition (s, a)) =
                (G₁.cost i s a - G₂.cost i s a) +
                γ * ((∫ s', v₂ s' ∂G₁.transition (s, a)) -
                  (∫ s', v₂ s' ∂G₂.transition (s, a))) := by ring
            rw [hsp]
            calc |(G₁.cost i s a - G₂.cost i s a) +
                    γ * ((∫ s', v₂ s' ∂G₁.transition (s, a)) -
                      (∫ s', v₂ s' ∂G₂.transition (s, a)))|
                ≤ |G₁.cost i s a - G₂.cost i s a| +
                  γ * |(∫ s', v₂ s' ∂G₁.transition (s, a)) -
                    (∫ s', v₂ s' ∂G₂.transition (s, a))| := by
                    simpa [abs_mul, abs_of_nonneg hγ_nn] using
                      abs_add_le (G₁.cost i s a - G₂.cost i s a)
                        (γ * ((∫ s', v₂ s' ∂G₁.transition (s, a)) -
                          (∫ s', v₂ s' ∂G₂.transition (s, a))))
              _ ≤ ε_c + γ * (ε_P * ‖v₂‖) :=
                  add_le_add (hcost s a) (mul_le_mul_of_nonneg_left (htrans v₂ s a) hγ_nn)
              _ = ε_c + γ * ε_P * ‖v₂‖ := by ring
      _ = ε_c + γ * ε_P * ‖v₂‖ := by simp
  have hlip : ‖v₁ - G₁.playerEvalOperator κ i v₂‖ ≤ γ * ‖v₁ - v₂‖ := by
    have hfix₁ : G₁.playerEvalOperator κ i v₁ = v₁ := G₁.stationaryValue_fixed κ i
    have hc := (G₁.player_value_operator_contracting κ i).dist_le_mul v₁ v₂
    rw [hfix₁] at hc
    simpa only [dist_eq_norm] using hc
  have htri : ‖v₁ - v₂‖ ≤
      ‖v₁ - G₁.playerEvalOperator κ i v₂‖ + ‖G₁.playerEvalOperator κ i v₂ - v₂‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (v₁ - G₁.playerEvalOperator κ i v₂) (G₁.playerEvalOperator κ i v₂ - v₂)
  have hbd_res : ε_c + γ * ε_P * ‖v₂‖ ≤
      ε_c + γ * ε_P * ((G₂.playerMDP i).costBound / (1 - γ)) := by
    linarith [mul_le_mul_of_nonneg_left hv₂_bd (mul_nonneg hγ_nn hεP)]
  rw [le_div_iff₀ h1mγ]; linarith

/-- **Approximate Nash equilibrium transfer between perturbed stochastic games (`17.37`,
[shapley1953]).**
Let `G₁, G₂ : GeneralMarkovGame ι S A` share admissible action sets
(`G₁.admissible = G₂.admissible`).
If every stationary profile's value for player `i` differs by at most `η` in sup-norm between `G₁`
and `G₂`, then for every initial probability measure `μ₀` and stationary profile `κ`:
1. `G₂.playerNashGap μ₀ κ i ≤ G₁.playerNashGap μ₀ κ i + 2 * η`.
2. In particular, every `ε`-Nash equilibrium of `G₁` is an `(ε + 2 * η)`-Nash equilibrium of `G₂`.
Adapted from [shapley1953] (differs from finite-game approximation transfer by bounding the exact
full-history policy-space Nash gap on arbitrary measurable state spaces). -/
@[main_result, cite shapley1953 "Transfer of approximate Nash equilibria across perturbed games"
  (relation := adapted)]
theorem stochastic_game_approx_nash_transfer
    (G₁ G₂ : GeneralMarkovGame ι S A) (hadm_eq : G₁.admissible = G₂.admissible)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (i : ι) {η : ℝ}
    (hval : ∀ κ' : StationaryProfile ι S A,
      ‖G₁.stationaryValue κ' i - G₂.stationaryValue κ' i‖ ≤ η)
    (κ : StationaryProfile ι S A) :
    G₂.playerNashGap μ₀ κ i ≤ G₁.playerNashGap μ₀ κ i + 2 * η ∧
    (∀ ε : ℝ, G₁.playerNashGap μ₀ κ i ≤ ε → G₂.playerNashGap μ₀ κ i ≤ ε + 2 * η) := by
  have hret_diff : ∀ κ' : StationaryProfile ι S A,
      |G₁.playerReturn (stationaryHistoryProfile κ') i μ₀ -
        G₂.playerReturn (stationaryHistoryProfile κ') i μ₀| ≤ η := fun κ' ↦ by
    rw [G₁.stationary_profile_value_eq_bellman_fixed_point κ' i μ₀,
      G₂.stationary_profile_value_eq_bellman_fixed_point κ' i μ₀,
      ← integral_sub ((G₁.stationaryValue κ' i).integrable μ₀)
        ((G₂.stationaryValue κ' i).integrable μ₀)]
    calc |∫ s, _ ∂μ₀| = ‖∫ s, _ ∂μ₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s, ‖G₁.stationaryValue κ' i s - G₂.stationaryValue κ' i s‖ ∂μ₀ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, η ∂μ₀ := integral_mono
          (((G₁.stationaryValue κ' i).integrable μ₀).sub
            ((G₂.stationaryValue κ' i).integrable μ₀)).norm (integrable_const _) fun s ↦
          (Real.norm_eq_abs _ ▸ BoundedMeasurable.abs_apply_le_norm
            (G₁.stationaryValue κ' i - G₂.stationaryValue κ' i) s).trans (hval κ')
      _ = η := by simp
  have hgap : G₂.playerNashGap μ₀ κ i ≤ G₁.playerNashGap μ₀ κ i + 2 * η := by
    obtain ⟨σ, hσM, hσadm, hσeq⟩ := (G₂.policy_space_nash_gap_sup_deviations μ₀ κ i).1
    rw [hσeq, deviateHistory_stationary_eq']
    have hσadm₁ : ∀ s, σ s (G₁.admissible i s) = 1 := by rwa [hadm_eq]
    have h1 := (G₁.policy_space_nash_gap_sup_deviations μ₀ κ i).2
      (G₁.playerNashGap μ₀ κ i) |>.mp le_rfl σ (fun _ ↦ σ.comap Prod.snd measurable_snd) hσadm₁
      (fun _ hs ↦ by rw [Kernel.comap_apply]; exact hσadm₁ hs.2)
    rw [deviateHistory_stationary_eq'] at h1
    have hd1 := (abs_le.mp (hret_diff κ)).1
    have hd2 := (abs_le.mp (hret_diff (updateStationary κ i σ))).2
    linarith
  exact ⟨hgap, fun _ hε ↦ by linarith⟩

end Approximation

/-! ### Part 3: Equilibrium perturbation and sensitivity (`17.38`) -/

section PerturbationSensitivity

/-- **Discount-factor sensitivity of stationary stochastic game values (`17.38`, [shapley1953]).**
Let `G₁, G₂ : GeneralMarkovGame ι S A` share identical stage cost and transition kernel for player
`i` (`G₁.cost i = G₂.cost i`, `G₁.transition = G₂.transition`). Then for every stationary profile
`κ`:
`‖G₁.stationaryValue κ i - G₂.stationaryValue κ i‖ ≤
  |(G₁.discount i : ℝ) - (G₂.discount i : ℝ)| * (G₂.playerMDP i).costBound /
    ((1 - (G₁.discount i : ℝ)) * (1 - (G₂.discount i : ℝ)))`.
Adapted from [shapley1953] (differs from finite-game continuity in discount factor by providing
an explicit quantitative Lipschitz bound on arbitrary measurable state spaces). -/
@[main_result, cite shapley1953 "Discount-factor perturbation sensitivity of stationary values"
  (relation := adapted)]
theorem equilibrium_perturbation_discount_sensitivity
    (G₁ G₂ : GeneralMarkovGame ι S A) (i : ι)
    (hcost : G₁.cost i = G₂.cost i) (htrans : G₁.transition = G₂.transition)
    (κ : StationaryProfile ι S A) :
    ‖G₁.stationaryValue κ i - G₂.stationaryValue κ i‖ ≤
      |(G₁.discount i : ℝ) - (G₂.discount i : ℝ)| * (G₂.playerMDP i).costBound /
        ((1 - (G₁.discount i : ℝ)) * (1 - (G₂.discount i : ℝ))) := by
  let v₁ := G₁.stationaryValue κ i
  let v₂ := G₂.stationaryValue κ i
  set γ₁ : ℝ := (G₁.discount i : ℝ)
  set γ₂ : ℝ := (G₂.discount i : ℝ)
  have h1mγ₁ : 0 < 1 - γ₁ := sub_pos.mpr (G₁.discount_lt_one i)
  have h1mγ₂ : 0 < 1 - γ₂ := sub_pos.mpr (G₂.discount_lt_one i)
  have hv₂_bd : ‖v₂‖ ≤ (G₂.playerMDP i).costBound / (1 - γ₂) := G₂.norm_stationaryValue_le κ i
  have hres : ‖G₁.playerEvalOperator κ i v₂ - v₂‖ ≤ |γ₁ - γ₂| * ‖v₂‖ := by
    refine (BoundedMeasurable.norm_le_iff
      (mul_nonneg (abs_nonneg _) (norm_nonneg v₂))).mpr fun s ↦ ?_
    have hfix₂ : G₂.playerEvalOperator κ i v₂ s = v₂ s :=
      congrFun (congrArg DFunLike.coe (G₂.stationaryValue_fixed κ i)) s
    rw [show (G₁.playerEvalOperator κ i v₂ - v₂) s =
        G₁.playerEvalOperator κ i v₂ s - G₂.playerEvalOperator κ i v₂ s by
      change G₁.playerEvalOperator κ i v₂ s - v₂ s = _; rw [hfix₂]]
    have hi₁ : Integrable (fun a ↦ (G₁.playerMDP i).actionValue v₂ s a)
        (jointStationaryKernel κ s) :=
      (G₁.stagePayoffCont i v₂ s).continuous
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi₂ : Integrable (fun a ↦ (G₂.playerMDP i).actionValue v₂ s a)
        (jointStationaryKernel κ s) :=
      (G₂.stagePayoffCont i v₂ s).continuous
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change |(∫ a, _ ∂jointStationaryKernel κ s) - (∫ a, _ ∂jointStationaryKernel κ s)| ≤ _
    rw [← integral_sub hi₁ hi₂]
    calc |∫ a, _ ∂jointStationaryKernel κ s| = ‖∫ a, _ ∂jointStationaryKernel κ s‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ a, ‖(G₁.playerMDP i).actionValue v₂ s a - (G₂.playerMDP i).actionValue v₂ s a‖
            ∂jointStationaryKernel κ s := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (|γ₁ - γ₂| * ‖v₂‖) ∂jointStationaryKernel κ s :=
          integral_mono (hi₁.sub hi₂).norm (integrable_const _) fun a ↦ by
            rw [Real.norm_eq_abs]
            change |(G₁.cost i s a + γ₁ * ∫ s', v₂ s' ∂G₁.transition (s, a)) -
              (G₂.cost i s a + γ₂ * ∫ s', v₂ s' ∂G₂.transition (s, a))| ≤ _
            rw [hcost, htrans]
            have hsp : (G₂.cost i s a + γ₁ * ∫ s', v₂ s' ∂G₂.transition (s, a)) -
                (G₂.cost i s a + γ₂ * ∫ s', v₂ s' ∂G₂.transition (s, a)) =
                (γ₁ - γ₂) * ∫ s', v₂ s' ∂G₂.transition (s, a) := by ring
            rw [hsp, abs_mul]
            exact mul_le_mul_of_nonneg_left (v₂.abs_integral_le_norm _) (abs_nonneg _)
      _ = |γ₁ - γ₂| * ‖v₂‖ := by simp
  have hlip : ‖v₁ - G₁.playerEvalOperator κ i v₂‖ ≤ γ₁ * ‖v₁ - v₂‖ := by
    have hfix₁ : G₁.playerEvalOperator κ i v₁ = v₁ := G₁.stationaryValue_fixed κ i
    have hc := (G₁.player_value_operator_contracting κ i).dist_le_mul v₁ v₂
    rw [hfix₁] at hc
    simpa only [dist_eq_norm] using hc
  have htri : ‖v₁ - v₂‖ ≤
      ‖v₁ - G₁.playerEvalOperator κ i v₂‖ + ‖G₁.playerEvalOperator κ i v₂ - v₂‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (v₁ - G₁.playerEvalOperator κ i v₂) (G₁.playerEvalOperator κ i v₂ - v₂)
  have hbd_mul : |γ₁ - γ₂| * ‖v₂‖ ≤ |γ₁ - γ₂| * ((G₂.playerMDP i).costBound / (1 - γ₂)) :=
    mul_le_mul_of_nonneg_left hv₂_bd (abs_nonneg _)
  have hle_div : ‖v₁ - v₂‖ ≤ (|γ₁ - γ₂| * ((G₂.playerMDP i).costBound / (1 - γ₂))) / (1 - γ₁) := by
    rw [le_div_iff₀ h1mγ₁]; linarith
  calc ‖v₁ - v₂‖ ≤ (|γ₁ - γ₂| * ((G₂.playerMDP i).costBound / (1 - γ₂))) / (1 - γ₁) := hle_div
    _ = |γ₁ - γ₂| * (G₂.playerMDP i).costBound / ((1 - γ₁) * (1 - γ₂)) := by
        field_simp [h1mγ₁.ne', h1mγ₂.ne']

/-- **Upper hemicontinuity of approximate Nash equilibria under game perturbations (`17.38`,
[fudenberg1991]).**
Let `G : GeneralMarkovGame ι S A`, `μ₀` be an initial probability measure, `κ` be an admissible
stationary profile, and `G_seq : ℕ → GeneralMarkovGame ι S A` be a sequence of perturbed games
sharing admissible action sets and discounts with `G` such that:
1. Uniform cost perturbation `|(G_seq n).cost i s a - G.cost i s a| ≤ ε_c n` with `ε_c → 0`.
2. Uniform transition-kernel integral perturbation
   `|∫ s', v s' ∂(G_seq n).transition (s, a) - ∫ s', v s' ∂G.transition (s, a)| ≤ ε_P n * ‖v‖`
   with `ε_P → 0`.
3. `κ` is an `ε_seq n`-Nash equilibrium of `G_seq n` (`(G_seq n).playerNashGap μ₀ κ i ≤ ε_seq n`)
   with `ε_seq → 0`.
Derived directly from `stochastic_game_approx_value_error_bound` and
`stochastic_game_approx_nash_transfer`, we conclude **`G.nashGap μ₀ κ = 0`**, so **`κ` is an exact
full-history policy-space Nash equilibrium** (`G.IsFullHistoryPolicySpaceNash μ₀ κ`) and stationary
policy-space Nash equilibrium of the limit game `G`.
Adapted from [fudenberg1991] (differs from finite-game graph closedness by deriving exact
full-history policy-space Nash closedness from simulation and transition perturbation bounds on
arbitrary measurable state spaces). -/
@[main_result, cite fudenberg1991 "Chapter 1, upper hemicontinuity of Nash equilibria"
  (relation := adapted)]
theorem equilibrium_perturbation_nash_gap_upper_hemi
    (G : GeneralMarkovGame ι S A) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (κ : StationaryProfile ι S A) (hadm : ∀ i s, κ.kernel i s (G.admissible i s) = 1)
    (G_seq : ℕ → GeneralMarkovGame ι S A)
    (hadm_eq : ∀ n, (G_seq n).admissible = G.admissible)
    (hγ_eq : ∀ n i, (G_seq n).discount i = G.discount i)
    (ε_c ε_P ε_seq : ℕ → ℝ)
    (hεc_nn : ∀ n, 0 ≤ ε_c n) (hεP_nn : ∀ n, 0 ≤ ε_P n)
    (hεc_zero : Tendsto ε_c atTop (𝓝 0)) (hεP_zero : Tendsto ε_P atTop (𝓝 0))
    (hε_zero : Tendsto ε_seq atTop (𝓝 0))
    (hcost_err : ∀ n i s a, |(G_seq n).cost i s a - G.cost i s a| ≤ ε_c n)
    (htrans_err : ∀ n (v : BoundedMeasurable S) s a,
      |(∫ s', v s' ∂(G_seq n).transition (s, a)) - (∫ s', v s' ∂G.transition (s, a))| ≤
        ε_P n * ‖v‖)
    (happrox : ∀ n i, (G_seq n).playerNashGap μ₀ κ i ≤ ε_seq n) :
    G.nashGap μ₀ κ = 0 ∧
    G.IsFullHistoryPolicySpaceNash μ₀ κ ∧
    G.IsStationaryPolicySpaceNash μ₀ κ := by
  have hiff := G.policy_space_nash_gap_nonneg_and_zero_iff μ₀ κ hadm
  have hle_zero : ∀ i : ι, G.playerNashGap μ₀ κ i ≤ 0 := fun i ↦ by
    set γ : ℝ := (G.discount i : ℝ)
    set C : ℝ := (G.playerMDP i).costBound / (1 - γ)
    let η : ℕ → ℝ := fun n ↦ (ε_c n + γ * ε_P n * C) / (1 - γ)
    have hη_zero : Tendsto η atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ε_c n + γ * ε_P n * C) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul, add_zero] using
          hεc_zero.add ((hεP_zero.const_mul γ).mul_const C)
      simpa only [zero_div] using h1.div_const (1 - γ)
    have hstep (n : ℕ) : G.playerNashGap μ₀ κ i ≤ ε_seq n + 2 * η n := by
      have hval : ∀ κ' : StationaryProfile ι S A,
          ‖(G_seq n).stationaryValue κ' i - G.stationaryValue κ' i‖ ≤ η n := fun κ' ↦ by
        have hb := stochastic_game_approx_value_error_bound (G_seq n) G i (hγ_eq n i)
          (hεc_nn n) (hεP_nn n) (hcost_err n i) (htrans_err n) κ'
        have hγ_cast : ((G_seq n).discount i : ℝ) = γ := congrArg (fun x : NNReal ↦ (x : ℝ))
          (hγ_eq n i)
        simpa only [η, hγ_cast, C] using hb
      have htr := (stochastic_game_approx_nash_transfer (G_seq n) G (hadm_eq n) μ₀ i hval κ).1
      linarith [happrox n i]
    have hsum_zero : Tendsto (fun n ↦ ε_seq n + 2 * η n) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using hε_zero.add (hη_zero.const_mul 2)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hsum_zero (Eventually.of_forall hstep)
  have hgap_zero : G.nashGap μ₀ κ = 0 :=
    le_antisymm (by
      calc G.nashGap μ₀ κ = ∑ i : ι, G.playerNashGap μ₀ κ i := rfl
        _ ≤ ∑ _i : ι, (0 : ℝ) := Finset.sum_le_sum fun i _ ↦ hle_zero i
        _ = 0 := by simp) hiff.2.1
  exact ⟨hgap_zero, hiff.2.2.1.mp hgap_zero, hiff.2.2.2.mp hgap_zero⟩

end PerturbationSensitivity

end OptimizationDynamics.GeneralMarkovGame
