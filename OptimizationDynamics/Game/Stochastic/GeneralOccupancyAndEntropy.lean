/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.GeneralActionValueAndGap
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset
public import OptimizationDynamics.DecisionProcess.General.OccupancyFlow
public import OptimizationDynamics.Foundations.Probability.Kernel.WeightedTV
public import OptimizationDynamics.Game.Stochastic.GeneralPoliciesAndCorrelated

/-!
# Occupancy-Measure Formulations and Entropy-Regularized Stochastic Games (`17.31`–`17.32`)

Builds directly on `OptimizationDynamics.Game.Stochastic.GeneralMarkovGame`,
`GeneralTransitionsAndValues`, `GeneralActionValueAndGap`, and
`OptimizationDynamics.DecisionProcess.General.OccupancyFlow` (arbitrary measurable state space `S`,
finite player set `ι`, state-dependent compact metric Borel action spaces `A i`) to formalize:

* **`17.31` (Occupancy-measure formulations, `[altman1999]`):**
  - `general_game_occupancy_flow_conservation`: for every correlated stationary policy `γ` and
    initial probability law `μ₀`, the induced normalized and unnormalized occupation measures of
    `G.playerMDP i` satisfy exact discounted flow conservation
    `ν_S = (1 - γ_i) • μ₀ + γ_i • (P_γ ∘ₘ ν_S)`, total-mass laws `1` and `(1 - γ_i)⁻¹`, and
    admissibility a.e.
  - `general_game_occupancy_return_and_tv_bound`: exact linearity of `G.correlatedPlayerReturn` in
    the occupation measure plus the uniform total-variation Lipschitz stability bound
    `|J_i(π₁) - J_i(π₂)| ≤ (C_i / (1 - γ_i)) * tvDist(ν₁, ν₂)`.
  - `nash_iff_occupancy_lp_optimality`: exact `iff` equivalence between full-history policy-space
    Nash equilibria (`G.IsFullHistoryPolicySpaceNash μ₀ κ`) and playerwise linear optimality of
    `ρ_{κ, i}` over **all** feasible discounted occupation flows (`IsDiscountedFlow`) of
    `G.bestResponseMDP κ i`!

* **`17.32` (Entropy-regularized stochastic games, `[cen2021]`, `[cen2022]`, `[geist2019]`):**
  - `negEntropy`, `softMin`, `softmaxPolicy` on any finite nonempty action space `A` (`τ > 0`).
  - `gibbs_variational_identity_and_unique_min`: exact Gibbs/Donsker–Varadhan identity
    `∑ p_a q_a + τ H_neg(p) - softMin τ q = τ KL(p ‖ softmaxPolicy τ q) ≥ 0` with unique minimizer
    `softmaxPolicy τ q`.
  - `soft_min_nonexpansive_and_bias_bound`: exact `1`-Lipschitzness in `ℓ_∞` and tight
    `0 ≤ min_a q_a - softMin τ q ≤ τ log |A|` approximation gap.
  - `entropy_reg_bellman_contraction_general`: on an **arbitrary measurable state space `S`** and
    finite nonempty action space `A`, the entropy-regularized Bellman operator on
    `BoundedMeasurable S`
    is a `γ`-contraction with a unique bounded measurable optimal soft value `v_τ*` satisfying
    `‖v_τ* - v*‖_∞ ≤ τ log |A| / (1 - γ)`.
  - `entropy_reg_qre_approx_nash`: every quantal response equilibrium (`QRE`) profile `κ_τ`
    (playing exact Gibbs softmax best responses at temperature `τ > 0`) on a `GeneralMarkovGame`
    with finite action spaces satisfies the unregularized `τ log |A_i| / (1 - γ_i)`-Nash bound
    `G.playerNashGap μ₀ κ_τ i ≤ τ * log |A_i| / (1 - γ_i)` (hence `QRE_τ → Nash` as `τ → 0⁺`!).

Note: Reuses verified repository BibTeX keys `[altman1999]`, `[cen2021]`, `[cen2022]`, and
`[geist2019]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMarkovGame

/-! ### Part 1: `17.31` — Occupancy-measure formulations on `GeneralMarkovGame` -/

section OccupancyFormulations

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace S]
  [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
  (G : GeneralMarkovGame ι S A)

/-- **Discounted occupancy-flow conservation for general stochastic games (`17.31`,
`[altman1999]`).** For any admissible correlated full-history policy `π`, player `i`, and initial
probability law `μ₀`:
1. The normalized occupation measure `ν_i = (G.playerMDP i).occupationMeasure π.toPolicy μ₀` is a
   feasible discounted occupation flow (`IsDiscountedFlow μ₀ ν_i`), satisfying the exact balance
   equation `ν_i.fst = (1 - γ_i) • μ₀ + γ_i • (P ∘ₘ ν_i)` and a.e. admissibility.
2. The unnormalized occupation measure `η_i = (G.playerMDP i).unnormalizedOccupationMeasure
   π.toPolicy μ₀` is a feasible unnormalized discounted flow with total mass `(1 - γ_i)⁻¹`.

This formalization differs from `[altman1999]` by treating player-specific discounts and
correlated full-history policies on arbitrary measurable state spaces and compact metric Borel
action spaces. -/
@[main_result, cite altman1999 "Chapter 3, discounted occupation flow conservation"
  (relation := adapted)]
theorem general_game_occupancy_flow_conservation
    (π : CorrelatedHistoryPolicy ι S A) (i : ι) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (hadm : (G.playerMDP i).IsAdmissiblePolicy π.toPolicy) :
    let M := G.playerMDP i
    let ν := M.occupationMeasure π.toPolicy μ₀
    let η := M.unnormalizedOccupationMeasure π.toPolicy μ₀
    M.IsDiscountedFlow μ₀ ν ∧
    M.IsUnnormalizedDiscountedFlow μ₀ η ∧
    ν.fst = (1 - (G.discount i : ℝ≥0∞)) • μ₀ +
      (G.discount i : ℝ≥0∞) • (G.transition ∘ₘ ν) ∧
    η Set.univ = (1 - (G.discount i : ℝ≥0∞))⁻¹ := by
  intro M ν η
  have hflow : M.IsDiscountedFlow μ₀ ν := M.occupationMeasure_isDiscountedFlow π.toPolicy μ₀ hadm
  have hunnorm : M.IsUnnormalizedDiscountedFlow μ₀ η :=
    M.isUnnormalizedDiscountedFlow_iff_isDiscountedFlow.mpr (by
      simpa only [ν, η, M.occupationMeasure_eq_smul_unnormalized π.toPolicy μ₀] using hflow)
  exact ⟨hflow, hunnorm, hflow.balance, M.unnormalizedOccupationMeasure_univ π.toPolicy μ₀⟩

/-- **Linearity and total-variation stability in occupancy measures (`17.31`, `[altman1999]`).**
For any two correlated full-history policies `π₁, π₂`, player `i`, and initial probability law `μ₀`:
1. Each player's return is an exact linear functional of the normalized occupation measure:
   `G.correlatedPlayerReturn π₁ i μ₀ = (1 - γ_i)⁻¹ * ∫ c_i dν₁`.
2. Returns are uniformly Lipschitz in total variation of the normalized occupation measures:
   `|J_i(π₁) - J_i(π₂)| ≤ (C_i / (1 - γ_i)) * (tvDist ν₁ ν₂).toReal`.

This formalization differs from `[altman1999]` by pairing exact occupancy linearity with a
total-variation stability bound on arbitrary measurable state spaces. -/
@[main_result, cite altman1999 "Chapter 3, linear return functional and stability"
  (relation := adapted)]
theorem general_game_occupancy_return_and_tv_bound
    (π₁ π₂ : CorrelatedHistoryPolicy ι S A) (i : ι) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    let M := G.playerMDP i
    let ν₁ := M.occupationMeasure π₁.toPolicy μ₀
    let ν₂ := M.occupationMeasure π₂.toPolicy μ₀
    (G.correlatedPlayerReturn π₁ i μ₀ =
      (1 - (G.discount i : ℝ))⁻¹ * ∫ p, G.cost i p.1 p.2 ∂ν₁) ∧
    |G.correlatedPlayerReturn π₁ i μ₀ - G.correlatedPlayerReturn π₂ i μ₀| ≤
      M.costBound / (1 - (G.discount i : ℝ)) * (tvDist ν₁ ν₂).toReal := by
  intro M ν₁ ν₂
  have h1 : G.correlatedPlayerReturn π₁ i μ₀ =
      (1 - (G.discount i : ℝ))⁻¹ * ∫ p, G.cost i p.1 p.2 ∂ν₁ :=
    M.discountedReturn_eq_integral_occupationMeasure π₁.toPolicy μ₀
  have h2 : G.correlatedPlayerReturn π₂ i μ₀ =
      (1 - (G.discount i : ℝ))⁻¹ * ∫ p, G.cost i p.1 p.2 ∂ν₂ :=
    M.discountedReturn_eq_integral_occupationMeasure π₂.toPolicy μ₀
  refine ⟨h1, ?_⟩
  have hinv_nn : 0 ≤ (1 - (G.discount i : ℝ))⁻¹ := inv_nonneg.mpr M.one_sub_discount_pos.le
  rw [h1, h2, ← mul_sub, abs_mul, abs_of_nonneg hinv_nn]
  have htv : |(∫ p, G.cost i p.1 p.2 ∂ν₁) - ∫ p, G.cost i p.1 p.2 ∂ν₂| ≤
      M.costBound * (tvDist ν₁ ν₂).toReal := by
    have hcb : 0 ≤ M.costBound := M.costBound_nonneg
    by_cases h0 : M.costBound = 0
    · have hcz : ∀ p : S × (∀ j, A j), G.cost i p.1 p.2 = 0 := fun p ↦
        abs_eq_zero.mp (le_antisymm (h0 ▸ M.abs_cost_le_costBound p.1 p.2) (abs_nonneg _))
      simp [hcz, h0]
    · have hpos : 0 < M.costBound := lt_of_le_of_ne hcb (Ne.symm h0)
      have hf : Measurable fun p : S × (∀ j, A j) ↦ G.cost i p.1 p.2 / M.costBound :=
        M.measurable_cost.div_const M.costBound
      have hfb : ∀ p : S × (∀ j, A j), |G.cost i p.1 p.2 / M.costBound| ≤ (1 : ℝ≥0) :=
        fun p ↦ by
          change |G.cost i p.1 p.2 / M.costBound| ≤ 1
          rw [abs_div, abs_of_pos hpos, div_le_one hpos]
          exact M.abs_cost_le_costBound p.1 p.2
      have hb := abs_integral_sub_le_weightedTV (W := fun _ ↦ (1 : ℝ≥0)) measurable_const hf hfb
        (μ := ν₁) (ν := ν₂) (by simp) (by simp)
      have hrew : (∫ p : S × (∀ j, A j), G.cost i p.1 p.2 / M.costBound ∂ν₁) -
          (∫ p : S × (∀ j, A j), G.cost i p.1 p.2 / M.costBound ∂ν₂) =
          ((∫ p : S × (∀ j, A j), G.cost i p.1 p.2 ∂ν₁) -
            ∫ p : S × (∀ j, A j), G.cost i p.1 p.2 ∂ν₂) / M.costBound := by
        rw [integral_div, integral_div, sub_div]
      rw [hrew, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hb
      simpa only [mul_comm, tvDist, weightedTV] using hb
  calc (1 - (G.discount i : ℝ))⁻¹ *
        |(∫ p, G.cost i p.1 p.2 ∂ν₁) - ∫ p, G.cost i p.1 p.2 ∂ν₂|
      ≤ (1 - (G.discount i : ℝ))⁻¹ * (M.costBound * (tvDist ν₁ ν₂).toReal) :=
        mul_le_mul_of_nonneg_left htv (inv_nonneg.mpr M.one_sub_discount_pos.le)
    _ = M.costBound / (1 - (G.discount i : ℝ)) * (tvDist ν₁ ν₂).toReal := by
        rw [div_eq_mul_inv]; ring

/-- **Nash equilibrium iff playerwise occupancy-measure LP optimality (`17.31`, `[altman1999]`).**
On an arbitrary `GeneralMarkovGame ι S A` (arbitrary measurable state space `S` and compact metric
Borel action spaces `A i`), an admissible stationary profile `κ` is a **full-history policy-space
Nash equilibrium** (`G.IsFullHistoryPolicySpaceNash μ₀ κ`) **if and only if** for every player `i`,
its induced normalized occupation measure `ν_i = (G.bestResponseMDP κ i).occupationMeasure
(stationaryPolicy (κ.kernel i)) μ₀` minimizes the linear cost functional
`ν ↦ ∫ p, (G.bestResponseMDP κ i).cost p.1 p.2 ∂ν` over **all** feasible discounted occupation
flows `(G.bestResponseMDP κ i).IsDiscountedFlow μ₀ ν`.

This formalization differs from `[altman1999]` by using `OccupancyFlow`'s measurable-state
Kuratowski–Ryll-Nardzewski realization theorem to establish exact equivalence against all
full-history behavioral deviations. -/
@[main_result, cite altman1999 "Chapter 3, occupancy-measure LP characterization"
  (relation := adapted)]
theorem nash_iff_occupancy_lp_optimality
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (κ : StationaryProfile ι S A)
    (hadm : ∀ j s, κ.kernel j s (G.admissible j s) = 1) :
    G.IsFullHistoryPolicySpaceNash μ₀ κ ↔
      ∀ i : ι,
        let Mi := G.bestResponseMDP κ i
        let νi := Mi.occupationMeasure (GeneralMDP.stationaryPolicy (κ.kernel i)) μ₀
        Mi.IsDiscountedFlow μ₀ νi ∧
        ∀ ν : Measure (S × A i), Mi.IsDiscountedFlow μ₀ ν →
          ∫ p, Mi.cost p.1 p.2 ∂νi ≤ ∫ p, Mi.cost p.1 p.2 ∂ν := by
  have hiff := (G.is_policy_space_nash_iff_induced_mdp_optimal μ₀ κ hadm).2.1
  rw [hiff]
  refine forall_congr' fun i ↦ ?_
  dsimp only
  let Mi := G.bestResponseMDP κ i
  have hκi : Mi.IsAdmissiblePolicy (GeneralMDP.stationaryPolicy (κ.kernel i)) :=
    ⟨fun _ ↦ hadm i _, fun _ _ _ ↦ hadm i _⟩
  have hνi_flow : Mi.IsDiscountedFlow μ₀
      (Mi.occupationMeasure (GeneralMDP.stationaryPolicy (κ.kernel i)) μ₀) :=
    Mi.occupationMeasure_isDiscountedFlow _ μ₀ hκi
  have hinv_pos : 0 < (1 - (Mi.discount : ℝ))⁻¹ := inv_pos.mpr Mi.one_sub_discount_pos
  obtain ⟨f, hf, hf_adm, -, hf_val, hf_opt⟩ := Mi.exists_optimal_stationary_policy_of_caratheodory
    (G.continuous_bestResponseMDP_cost_right κ i) (G.setwiseContinuous_bestResponseMDP κ i)
  have hf_admp : Mi.IsAdmissiblePolicy (GeneralMDP.deterministicPolicy f hf) := by
    refine ⟨fun s ↦ ?_, fun _ _ s ↦ ?_⟩
    · change (Kernel.deterministic f hf s) (G.admissible i s) = 1
      rw [Kernel.deterministic_apply' _ _ (G.isCompact_admissible i s).isClosed.measurableSet,
        Set.indicator_of_mem (show f s ∈ G.admissible i s from hf_adm s)]
    · change (Kernel.deterministic f hf s) (G.admissible i s) = 1
      rw [Kernel.deterministic_apply' _ _ (G.isCompact_admissible i s).isClosed.measurableSet,
        Set.indicator_of_mem (show f s ∈ G.admissible i s from hf_adm s)]
  have hκ_ret : Mi.discountedReturn (GeneralMDP.stationaryPolicy (κ.kernel i)) μ₀ =
      ∫ s, G.stationaryValue κ i s ∂μ₀ := by
    have hbr := (G.best_response_mdp_action_value_eq κ i (κ.kernel i)).2 μ₀
    have hself : deviateHistory (stationaryHistoryProfile κ) i (κ.kernel i)
        (fun _ ↦ (κ.kernel i).comap Prod.snd measurable_snd) =
        stationaryHistoryProfile κ := by
      rw [deviateHistory_stationary_eq']
      congr 1; cases κ; dsimp only [updateStationary]; congr 1; funext j
      by_cases h : j = i
      · subst h; rw [dite_eq_left rfl]
      · rw [dite_eq_right h]
    rw [hself, G.stationary_profile_value_eq_bellman_fixed_point κ i μ₀] at hbr
    exact hbr.symm
  constructor
  · intro heq
    refine ⟨hνi_flow, fun ν hν ↦ ?_⟩
    obtain ⟨π, _, _, hπadm, hπeq⟩ := Mi.isDiscountedFlow_iff_exists_history_policy.mp hν
    have hle : Mi.discountedReturn (GeneralMDP.stationaryPolicy (κ.kernel i)) μ₀ ≤
        Mi.discountedReturn π μ₀ := by
      have h1 := hf_opt π μ₀ hπadm
      have h2 := hf_val μ₀
      linarith
    rw [Mi.discountedReturn_eq_integral_occupationMeasure _ μ₀,
      Mi.discountedReturn_eq_integral_occupationMeasure _ μ₀, hπeq] at hle
    exact le_of_mul_le_mul_left hle hinv_pos
  · rintro ⟨_, hlp⟩
    have hle1 : ∫ s, (Mi.optimalValueBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i)) s ∂μ₀ ≤
        ∫ s, G.stationaryValue κ i s ∂μ₀ := by
      have := hf_opt (GeneralMDP.stationaryPolicy (κ.kernel i)) μ₀ hκi
      linarith [hf_val μ₀, hκ_ret]
    have hle2 : ∫ s, G.stationaryValue κ i s ∂μ₀ ≤
        ∫ s, (Mi.optimalValueBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i)) s ∂μ₀ := by
      have hνf := Mi.occupationMeasure_isDiscountedFlow _ μ₀ hf_admp
      have h := mul_le_mul_of_nonneg_left (hlp _ hνf) hinv_pos.le
      rw [← Mi.discountedReturn_eq_integral_occupationMeasure _ μ₀,
        ← Mi.discountedReturn_eq_integral_occupationMeasure _ μ₀] at h
      linarith [hf_val μ₀, hκ_ret]
    exact le_antisymm hle2 hle1

end OccupancyFormulations

/-! ### Part 2: `17.32` — Entropy-regularized stochastic games (`[cen2021]`, `[geist2019]`) -/

section EntropyRegularized

/-- Negative Shannon entropy `H_neg(p) = ∑ a, p a * log (p a)` (with Lean's `0 * log 0 = 0`). -/
noncomputable def negEntropy {B : Type*} [Fintype B] (p : B → ℝ) : ℝ :=
  ∑ a : B, p a * Real.log (p a)

/-- Soft-minimum (negative log-sum-exp) operator at temperature `τ > 0`:
`softMin τ q = -τ * log (∑ a, exp (-q a / τ))`. -/
noncomputable def softMin {B : Type*} [Fintype B] (τ : ℝ) (q : B → ℝ) : ℝ :=
  -τ * Real.log (∑ a : B, Real.exp (-q a / τ))

/-- Gibbs / softmax policy at temperature `τ > 0`:
`softmaxPolicy τ q a = exp (-q a / τ) / ∑ b, exp (-q b / τ)`. -/
noncomputable def softmaxPolicy {B : Type*} [Fintype B] (τ : ℝ) (q : B → ℝ) (a : B) : ℝ :=
  Real.exp (-q a / τ) / ∑ b : B, Real.exp (-q b / τ)

/-- Exact positivity and unit-sum normalization of `softmaxPolicy`. -/
theorem softmaxPolicy_mem_simplex {B : Type*} [Fintype B] [Nonempty B] (τ : ℝ) (q : B → ℝ) :
    (∀ a : B, 0 < softmaxPolicy τ q a) ∧ ∑ a : B, softmaxPolicy τ q a = 1 := by
  have hZ : 0 < ∑ b : B, Real.exp (-q b / τ) :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos _) univ_nonempty
  refine ⟨fun a ↦ div_pos (Real.exp_pos _) hZ, ?_⟩
  dsimp only [softmaxPolicy]
  rw [← Finset.sum_div, div_self hZ.ne']

/-- **Gibbs variational identity and unique softmax minimizer (`17.32`, `[geist2019]`,
`[cen2021]`).** For any finite nonempty action set `B`, temperature `τ > 0`, cost vector
`q : B → ℝ`,
and probability vector `p ∈ Δ(B)`:
1. Exact KL gap identity:
   `∑ a, p a * q a + τ * negEntropy p - softMin τ q = τ * ∑ a, p a * log (p a / π*(a))`
   where `π* = softmaxPolicy τ q`.
2. Nonnegativity (`softMin τ q ≤ ∑ a, p a * q a + τ * negEntropy p`) with exact equality at
   `p = π*`.
3. Strict uniqueness: equality holds **if and only if** `p = softmaxPolicy τ q`.

This formalization differs from `[geist2019]` and `[cen2021]` by stating the exact Gibbs
variational KL decomposition with strict uniqueness on arbitrary finite nonempty types `B`. -/
@[main_result, cite geist2019 "Section 3, Legendre-Fenchel duality for negative entropy"
  (relation := adapted)]
theorem gibbs_variational_identity_and_unique_min {B : Type*} [Fintype B] [Nonempty B]
    {τ : ℝ} (hτ : 0 < τ) (q p : B → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a : B, p a = 1) :
    let π := softmaxPolicy τ q
    (∑ a : B, p a * q a + τ * negEntropy p - softMin τ q =
      τ * ∑ a : B, p a * Real.log (p a / π a)) ∧
    softMin τ q ≤ ∑ a : B, p a * q a + τ * negEntropy p ∧
    (∑ a : B, p a * q a + τ * negEntropy p = softMin τ q ↔ p = π) := by
  intro π
  have hZ_pos : 0 < ∑ b : B, Real.exp (-q b / τ) :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos _) univ_nonempty
  have hπ_pos : ∀ a, 0 < π a := (softmaxPolicy_mem_simplex τ q).1
  have hπ_sum : ∑ a : B, π a = 1 := (softmaxPolicy_mem_simplex τ q).2
  have hid : ∑ a : B, p a * q a + τ * negEntropy p - softMin τ q =
      τ * ∑ a : B, p a * Real.log (p a / π a) := by
    have hlogπ : ∀ a : B, τ * Real.log (π a) = -q a + softMin τ q := fun a ↦ by
      dsimp only [π, softmaxPolicy, softMin]
      rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
      have hmul_div : τ * (-q a / τ) = -q a := by field_simp [hτ.ne']
      calc τ * (-q a / τ - Real.log (∑ b : B, Real.exp (-q b / τ)))
          = τ * (-q a / τ) + -τ * Real.log (∑ b : B, Real.exp (-q b / τ)) := by ring
        _ = -q a + -τ * Real.log (∑ b : B, Real.exp (-q b / τ)) := by rw [hmul_div]
    have hterm : ∀ a : B, p a * q a + τ * (p a * Real.log (p a)) - p a * softMin τ q =
        τ * (p a * Real.log (p a / π a)) := fun a ↦ by
      by_cases ha : p a = 0
      · simp [ha]
      · have hpa : 0 < p a := lt_of_le_of_ne (hp0 a) (Ne.symm ha)
        rw [Real.log_div hpa.ne' (hπ_pos a).ne']
        linear_combination p a * hlogπ a
    have hsum_id : ∑ a : B, (p a * q a + τ * (p a * Real.log (p a)) - p a * softMin τ q) =
        ∑ a : B, τ * (p a * Real.log (p a / π a)) :=
      Finset.sum_congr rfl fun a _ ↦ hterm a
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hp1, one_mul] at hsum_id
    simpa only [negEntropy] using hsum_id
  -- Exact strict Gibbs inequality via log(x) ≤ x - 1 with equality iff x = 1.
  have hkl_term : ∀ a : B, p a - π a ≤ p a * Real.log (p a / π a) := fun a ↦ by
    by_cases ha : p a = 0
    · simp only [ha, zero_sub, zero_div, Real.log_zero, zero_mul]; linarith [hπ_pos a]
    · have hpa : 0 < p a := lt_of_le_of_ne (hp0 a) (Ne.symm ha)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hπ_pos a) hpa)
      have hneg : Real.log (π a / p a) = -Real.log (p a / π a) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg] at hlog
      have := mul_le_mul_of_nonneg_left hlog hpa.le
      rw [mul_sub, mul_div_cancel₀ _ hpa.ne', mul_one] at this
      linarith
  have hkl_nn : 0 ≤ ∑ a : B, p a * Real.log (p a / π a) := by
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ univ) ↦ hkl_term a
    simp only [Finset.sum_sub_distrib, hp1, hπ_sum, sub_self] at hsum
    exact hsum
  refine ⟨hid, by nlinarith, ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩⟩
  · have hkl0 : ∑ a : B, p a * Real.log (p a / π a) = 0 := by nlinarith
    have hdiff0 : ∑ a : B, (p a * Real.log (p a / π a) - (p a - π a)) = 0 := by
      simp only [Finset.sum_sub_distrib, hkl0, hp1, hπ_sum, sub_self]
    have hzero : ∀ a ∈ univ, p a * Real.log (p a / π a) - (p a - π a) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sub_nonneg.mpr (hkl_term a)).mp hdiff0
    funext a
    have ha0 := hzero a (mem_univ a)
    by_cases hpz : p a = 0
    · simp [hpz] at ha0; linarith [hπ_pos a]
    · have hpa : 0 < p a := lt_of_le_of_ne (hp0 a) (Ne.symm hpz)
      have hlog_eq : Real.log (π a / p a) = π a / p a - 1 := by
        have hneg : Real.log (π a / p a) = -Real.log (p a / π a) := by
          rw [← Real.log_inv, inv_div]
        rw [hneg]
        have : p a * (-Real.log (p a / π a)) = p a * (π a / p a - 1) := by
          rw [mul_sub, mul_div_cancel₀ _ hpa.ne', mul_one]; linarith
        exact mul_left_cancel₀ hpa.ne' this
      have hratio : π a / p a = 1 := by
        by_contra hne
        have hstrict := Real.log_lt_sub_one_of_pos (div_pos (hπ_pos a) hpa) hne
        linarith
      exact ((div_eq_one_iff_eq hpa.ne').mp hratio).symm
  · subst heq
    have hkl0 : ∑ a : B, π a * Real.log (π a / π a) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by rw [div_self (hπ_pos a).ne', Real.log_one, mul_zero]
    rw [hkl0, mul_zero] at hid
    linarith

/-- **Soft-min nonexpansiveness and exact `τ log |B|` approximation gap (`17.32`, `[geist2019]`,
`[cen2021]`).** For any finite nonempty `B` and `τ > 0`:
1. `|softMin τ q₁ - softMin τ q₂| ≤ max_a |q₁ a - q₂ a|`;
2. `0 ≤ (min_a q a) - softMin τ q ≤ τ * log |B|`.

This formalization differs from `[geist2019]` and `[cen2021]` by stating both the exact `ℓ_∞`
nonexpansiveness and sharp two-sided bias bounds on arbitrary finite nonempty types `B`. -/
@[main_result, cite geist2019 "Section 3, log-sum-exp approximation bounds"
  (relation := adapted)]
theorem soft_min_nonexpansive_and_bias_bound {B : Type*} [Fintype B] [Nonempty B]
    {τ : ℝ} (hτ : 0 < τ) (q₁ q₂ : B → ℝ) :
    |softMin τ q₁ - softMin τ q₂| ≤ (univ.sup' univ_nonempty fun a : B ↦ |q₁ a - q₂ a|) ∧
    0 ≤ (univ.inf' univ_nonempty q₁) - softMin τ q₁ ∧
    (univ.inf' univ_nonempty q₁) - softMin τ q₁ ≤ τ * Real.log (Fintype.card B) := by
  have hmono : ∀ u v : B → ℝ, ∀ d : ℝ, (∀ a, v a ≤ u a + d) → softMin τ v ≤ softMin τ u + d := by
    intro u v d hle
    have hZ1 : 0 < ∑ a : B, Real.exp (-u a / τ) :=
      Finset.sum_pos (fun a _ ↦ Real.exp_pos _) univ_nonempty
    have hZ2 : 0 < ∑ a : B, Real.exp (-v a / τ) :=
      Finset.sum_pos (fun a _ ↦ Real.exp_pos _) univ_nonempty
    have hsum : Real.exp (-d / τ) * ∑ a : B, Real.exp (-u a / τ) ≤
        ∑ a : B, Real.exp (-v a / τ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : (-d - u a) / τ ≤ -v a / τ := div_le_div_of_nonneg_right (by linarith [hle a]) hτ.le
      calc -d / τ + -u a / τ = (-d - u a) / τ := by ring
        _ ≤ -v a / τ := this
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hZ1) hsum
    rw [Real.log_mul (Real.exp_pos _).ne' hZ1.ne', Real.log_exp] at hlog
    dsimp only [softMin]
    have := mul_le_mul_of_nonneg_left hlog hτ.le
    have hτd : τ * (-d / τ) = -d := by field_simp [hτ.ne']
    linarith
  set d := univ.sup' univ_nonempty fun a : B ↦ |q₁ a - q₂ a|
  have h1 := hmono q₂ q₁ d fun a ↦ by
    have ha := (le_abs_self (q₁ a - q₂ a)).trans
      (Finset.le_sup' (fun b ↦ |q₁ b - q₂ b|) (mem_univ a))
    linarith
  have h2 := hmono q₁ q₂ d fun a ↦ by
    have ha := Finset.le_sup' (fun b ↦ |q₁ b - q₂ b|) (mem_univ a)
    rw [abs_sub_comm] at ha
    linarith [(le_abs_self (q₂ a - q₁ a)).trans ha]
  set m := univ.inf' univ_nonempty q₁
  obtain ⟨aStar, _, haStar⟩ := Finset.exists_mem_eq_inf' univ_nonempty q₁
  have hZ_pos : 0 < ∑ a : B, Real.exp (-q₁ a / τ) :=
    Finset.sum_pos (fun a _ ↦ Real.exp_pos _) univ_nonempty
  have hlo : Real.exp (-m / τ) ≤ ∑ a : B, Real.exp (-q₁ a / τ) := by
    have hmeq : m = q₁ aStar := haStar
    rw [hmeq]
    exact Finset.single_le_sum (f := fun a : B ↦ Real.exp (-q₁ a / τ))
      (fun a _ ↦ (Real.exp_pos _).le) (mem_univ aStar)
  have hhi : ∑ a : B, Real.exp (-q₁ a / τ) ≤ (Fintype.card B : ℝ) * Real.exp (-m / τ) := by
    calc ∑ a : B, Real.exp (-q₁ a / τ)
        ≤ ∑ _a : B, Real.exp (-m / τ) := Finset.sum_le_sum fun a _ ↦
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (by linarith [Finset.inf'_le q₁ (mem_univ a)]) hτ.le)
      _ = (Fintype.card B : ℝ) * Real.exp (-m / τ) := by simp
  have hcard_pos : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
  have hlog_lo := Real.log_le_log (Real.exp_pos _) hlo
  have hlog_hi := Real.log_le_log hZ_pos hhi
  rw [Real.log_exp] at hlog_lo
  rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_hi
  have hτm : τ * (-m / τ) = -m := by field_simp [hτ.ne']
  dsimp only [softMin]
  have h1' : softMin τ q₁ - softMin τ q₂ ≤ d := by linarith [h1]
  have h2' : softMin τ q₂ - softMin τ q₁ ≤ d := by linarith [h2]
  refine ⟨abs_le.mpr ⟨?_, h1'⟩, ?_, ?_⟩
  · change -d ≤ softMin τ q₁ - softMin τ q₂; linarith [h2']
  · have h := mul_le_mul_of_nonneg_left hlog_lo hτ.le
    rw [hτm] at h; linarith
  · have h := mul_le_mul_of_nonneg_left hlog_hi hτ.le
    have hmul : τ * (Real.log (Fintype.card B) + -m / τ) = τ * Real.log (Fintype.card B) - m := by
      rw [mul_add, hτm]; ring
    rw [hmul] at h; linarith

/-- **Entropy-regularized single-player Bellman contraction on arbitrary measurable state spaces
(`17.32`, `[geist2019]`, `[cen2021]`).**
For any measurable state space `S`, finite nonempty action space `B`, bounded jointly measurable
cost `c : S → B → ℝ` (`|c s a| ≤ C`), Markov transition kernel `P : Kernel (S × B) S`, discount
`γ ∈ [0, 1)`, and temperature `τ > 0`, the entropy-regularized Bellman operator
`(T_τ v)(s) = softMin τ (fun a ↦ c s a + γ * ∫ s', v s' ∂P(s, a))`
on `BoundedMeasurable S` is a `γ`-contraction in the sup norm with a unique fixed point `v_τ*`,
whose gap to the unregularized Bellman fixed point `v*` obeys
`‖v_τ* - v*‖ ≤ τ * log |B| / (1 - γ)`.

This formalization differs from `[geist2019]` and `[cen2021]` by establishing the exact contraction
and bias bound on arbitrary measurable state spaces `S` via `BoundedMeasurable S`. -/
@[main_result, cite geist2019 "Section 3, regularized Bellman operator contraction"
  (relation := adapted)]
theorem entropy_reg_bellman_contraction_general {S B : Type*} [MeasurableSpace S]
    [Fintype B] [Nonempty B]
    [MeasurableSpace B]
    (P : Kernel (S × B) S) [IsMarkovKernel P]
    (c : S → B → ℝ) (C : ℝ) (hC : ∀ s a, |c s a| ≤ C)
    (hmc : ∀ a : B, Measurable fun s ↦ c s a)
    {γ τ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hτ : 0 < τ) :
    let qOf : (BoundedMeasurable S) → S → B → ℝ :=
      fun v s a ↦ c s a + γ * ∫ s', v s' ∂P (s, a)
    let Tsoft : BoundedMeasurable S → S → ℝ := fun v s ↦ softMin τ (qOf v s)
    let Thard : BoundedMeasurable S → S → ℝ := fun v s ↦ univ.inf' univ_nonempty (qOf v s)
    (∀ v w : BoundedMeasurable S, ∀ s : S, |Tsoft v s - Tsoft w s| ≤ γ * ‖v - w‖) ∧
    (∃ vSoft vHard : BoundedMeasurable S,
      (∀ s, Tsoft vSoft s = vSoft s) ∧
      (∀ s, Thard vHard s = vHard s) ∧
      ‖vSoft - vHard‖ ≤ τ * Real.log (Fintype.card B) / (1 - γ)) := by
  intro qOf Tsoft Thard
  have hmeas_q : ∀ (v : BoundedMeasurable S) (a : B), Measurable fun s ↦ qOf v s a := fun v a ↦ by
    refine (hmc a).add (measurable_const.mul ?_)
    have hm_prod : Measurable fun p : S × B ↦ ∫ s', v s' ∂P p :=
      ((v.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × B))).integral_kernel_prod_right' (κ := P)).measurable
    exact hm_prod.comp (measurable_id.prodMk measurable_const)
  have hbd_q : ∀ (v : BoundedMeasurable S) (s : S) (a : B), |qOf v s a| ≤ C + γ * ‖v‖ :=
    fun v s a ↦ by
      calc |c s a + γ * ∫ s', v s' ∂P (s, a)|
          ≤ |c s a| + |γ * ∫ s', v s' ∂P (s, a)| := abs_add_le _ _
        _ = |c s a| + γ * |∫ s', v s' ∂P (s, a)| := by rw [abs_mul, abs_of_nonneg hγ0]
        _ ≤ C + γ * ‖v‖ := add_le_add (hC s a)
            (mul_le_mul_of_nonneg_left (v.abs_integral_le_norm (P (s, a))) hγ0)
  have hcard_pos : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
  have hlog_nn : 0 ≤ Real.log (Fintype.card B) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := B))
  let mkSoftBM : BoundedMeasurable S → BoundedMeasurable S := fun v ↦
    { toFun := Tsoft v
      measurable_toFun := by
        dsimp only [Tsoft, softMin]
        exact measurable_const.mul (Measurable.log
          (Finset.measurable_sum univ fun a _ ↦ ((hmeas_q v a).neg.div_const τ).exp))
      exists_bound := ⟨C + γ * ‖v‖ + τ * Real.log (Fintype.card B), fun s ↦ by
        have hb := soft_min_nonexpansive_and_bias_bound hτ (qOf v s) (qOf v s)
        have hmin_bd : |univ.inf' univ_nonempty (qOf v s)| ≤ C + γ * ‖v‖ := by
          obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' univ_nonempty (qOf v s)
          rw [ha₀]; exact hbd_q v s a₀
        rw [abs_le] at hmin_bd ⊢
        constructor <;> linarith [hb.2.1, hb.2.2]⟩ }
  let mkHardBM : BoundedMeasurable S → BoundedMeasurable S := fun v ↦
    { toFun := Thard v
      measurable_toFun := by
        have hrec : ∀ t : Finset B, (ht : t.Nonempty) →
            Measurable fun s ↦ t.inf' ht (qOf v s) := fun t ↦ by
          classical
          refine Finset.induction_on t (fun h ↦ (Finset.not_nonempty_empty h).elim)
            fun a t _ ih _ ↦ ?_
          by_cases ht : t.Nonempty
          · have heq : (fun s ↦ (insert a t).inf' (insert_nonempty a t) (qOf v s)) =
                fun s ↦ min (qOf v s a) (t.inf' ht (qOf v s)) :=
              funext fun s ↦ Finset.inf'_insert ht (qOf v s)
            rw [heq]
            exact (hmeas_q v a).min (ih ht)
          · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
            subst hte
            have heq : (fun s ↦ (insert a (∅ : Finset B)).inf' (insert_nonempty a ∅) (qOf v s)) =
                fun s ↦ qOf v s a := funext fun s ↦ Finset.inf'_singleton _
            rw [heq]
            exact hmeas_q v a
        exact hrec univ univ_nonempty
      exists_bound := ⟨C + γ * ‖v‖, fun s ↦ by
        obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' univ_nonempty (qOf v s)
        change |univ.inf' univ_nonempty (qOf v s)| ≤ C + γ * ‖v‖
        rw [ha₀]; exact hbd_q v s a₀⟩ }
  have hq_lip : ∀ (v w : BoundedMeasurable S) (s : S) (a : B),
      |qOf v s a - qOf w s a| ≤ γ * ‖v - w‖ := fun v w s a ↦ by
    have hdiff : qOf v s a - qOf w s a = γ * ∫ s', (v - w) s' ∂P (s, a) := by
      dsimp only [qOf]
      rw [add_sub_add_left_eq_sub, ← mul_sub,
        show (fun s' ↦ (v - w) s') = fun s' ↦ v s' - w s' from rfl,
        integral_sub (v.integrable _) (w.integrable _)]
    rw [hdiff, abs_mul, abs_of_nonneg hγ0]
    exact mul_le_mul_of_nonneg_left ((v - w).abs_integral_le_norm (P (s, a))) hγ0
  have hsoft_lip : ∀ v w : BoundedMeasurable S, ∀ s : S,
      |Tsoft v s - Tsoft w s| ≤ γ * ‖v - w‖ := fun v w s ↦
    (soft_min_nonexpansive_and_bias_bound hτ (qOf v s) (qOf w s)).1.trans
      (Finset.sup'_le _ _ fun a _ ↦ hq_lip v w s a)
  have hhard_lip : ∀ v w : BoundedMeasurable S, ∀ s : S,
      |Thard v s - Thard w s| ≤ γ * ‖v - w‖ := fun v w s ↦ by
    have h1 : Thard v s ≤ Thard w s + γ * ‖v - w‖ := by
      obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' univ_nonempty (qOf w s)
      calc Thard v s ≤ qOf v s a₀ := Finset.inf'_le _ (mem_univ a₀)
        _ ≤ qOf w s a₀ + γ * ‖v - w‖ := by linarith [(le_abs_self _).trans (hq_lip v w s a₀)]
        _ = Thard w s + γ * ‖v - w‖ := by rw [← ha₀]
    have h2 : Thard w s ≤ Thard v s + γ * ‖v - w‖ := by
      obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' univ_nonempty (qOf v s)
      calc Thard w s ≤ qOf w s a₀ := Finset.inf'_le _ (mem_univ a₀)
        _ ≤ qOf v s a₀ + γ * ‖v - w‖ := by
            have := hq_lip v w s a₀; rw [abs_sub_comm] at this
            linarith [(le_abs_self _).trans this]
        _ = Thard v s + γ * ‖v - w‖ := by rw [← ha₀]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hconS : ContractingWith ⟨γ, hγ0⟩ mkSoftBM :=
    ⟨hγ1, LipschitzWith.of_dist_le_mul fun v w ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      refine (BoundedMeasurable.norm_le_iff (by positivity)).mpr fun s ↦ ?_
      exact hsoft_lip v w s⟩
  have hconH : ContractingWith ⟨γ, hγ0⟩ mkHardBM :=
    ⟨hγ1, LipschitzWith.of_dist_le_mul fun v w ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      refine (BoundedMeasurable.norm_le_iff (by positivity)).mpr fun s ↦ ?_
      exact hhard_lip v w s⟩
  let vSoft := hconS.fixedPoint mkSoftBM
  let vHard := hconH.fixedPoint mkHardBM
  have hfixS : ∀ s, Tsoft vSoft s = vSoft s := fun s ↦ by
    have h : (mkSoftBM vSoft) s = vSoft s :=
      congrArg (fun u : BoundedMeasurable S ↦ u s) hconS.fixedPoint_isFixedPt
    exact h
  have hfixH : ∀ s, Thard vHard s = vHard s := fun s ↦ by
    have h : (mkHardBM vHard) s = vHard s :=
      congrArg (fun u : BoundedMeasurable S ↦ u s) hconH.fixedPoint_isFixedPt
    exact h
  have hgap_norm : ‖vSoft - vHard‖ ≤ τ * Real.log (Fintype.card B) / (1 - γ) := by
    have hstep : ‖vSoft - vHard‖ ≤ γ * ‖vSoft - vHard‖ + τ * Real.log (Fintype.card B) := by
      refine (BoundedMeasurable.norm_le_iff (by positivity)).mpr fun s ↦ ?_
      change |vSoft s - vHard s| ≤ _
      rw [← hfixS s, ← hfixH s]
      have htri : |Tsoft vSoft s - Thard vHard s| ≤
          |Tsoft vSoft s - Tsoft vHard s| + |Tsoft vHard s - Thard vHard s| := by
        calc |Tsoft vSoft s - Thard vHard s|
            = |(Tsoft vSoft s - Tsoft vHard s) + (Tsoft vHard s - Thard vHard s)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have hb := soft_min_nonexpansive_and_bias_bound hτ (qOf vHard s) (qOf vHard s)
      have hbias : |Tsoft vHard s - Thard vHard s| ≤ τ * Real.log (Fintype.card B) := by
        rw [abs_sub_comm, abs_of_nonneg hb.2.1]; exact hb.2.2
      exact htri.trans (add_le_add (hsoft_lip vSoft vHard s) hbias)
    rw [le_div_iff₀ (sub_pos.mpr hγ1)]
    linarith
  exact ⟨hsoft_lip, vSoft, vHard, hfixS, hfixH, hgap_norm⟩

/-- **Quantal response equilibrium (QRE) approximation to Nash equilibrium (`17.32`,
`[cen2021]`, `[cen2022]`).**
On any `GeneralMarkovGame ι S A` with finite action spaces `A i`,
if a stationary profile `κ` is a temperature-`τ` quantal response equilibrium — i.e.,
at every state `s` and for every player `i`, `κ.kernel i s` plays the exact Gibbs softmax best
response `softmaxPolicy τ (G.playerMarginalActionValue κ i s)` — then:
1. Every player's expected marginal action value satisfies
   `v_i^κ(s) ≤ min_{a_i} Q_i^κ(s, a_i) + τ * log |A i|` uniformly over all `s : S`.
2. Hence `κ` is an unregularized **`τ * log |A i| / (1 - γ_i)`-Nash equilibrium**:
   `G.playerNashGap μ₀ κ i ≤ τ * Real.log (Fintype.card (A i)) / (1 - (G.discount i : ℝ))`
   for every initial probability law `μ₀` and every player `i` (converging to exact Nash as
   `τ → 0⁺`!).

This formalization differs from `[cen2021]` and `[cen2022]` by proving the sharp `O(τ log |A_i|)`
QRE-to-Nash bound for general-sum stochastic games on arbitrary measurable state spaces. -/
@[main_result, cite cen2021 "Section 3, entropy-regularized QRE approximation bound"
  (relation := adapted)]
theorem entropy_reg_qre_approx_nash
    {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (G : GeneralMarkovGame ι S A)
    (κ : StationaryProfile ι S A)
    {τ : ℝ} (hτ : 0 < τ)
    (hqre : ∀ (i : ι) (s : S) (a : A i),
      ((κ.kernel i s) {a}).toReal = softmaxPolicy τ (G.playerMarginalActionValue κ i s) a)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (i : ι) :
    (∀ s : S, ∀ a : A i,
      -τ * Real.log (Fintype.card (A i)) ≤ G.playerAdvantage κ i s a) ∧
    G.playerNashGap μ₀ κ i ≤ τ * Real.log (Fintype.card (A i)) / (1 - (G.discount i : ℝ)) := by
  have hadv_bd : ∀ s : S, ∀ a : A i,
      -τ * Real.log (Fintype.card (A i)) ≤ G.playerAdvantage κ i s a := fun s a ↦ by
    set q := G.playerMarginalActionValue κ i s
    set π := softmaxPolicy τ q
    have hπ := softmaxPolicy_mem_simplex τ q
    have hval_eq : G.stationaryValue κ i s = ∑ b : A i, π b * q b := by
      have hmarg := (G.player_action_value_bellman_and_marginal κ i s).2.2.2
      change ∫ b : A i, (q b - G.stationaryValue κ i s) ∂κ.kernel i s = 0 at hmarg
      have hqi : Integrable q (κ.kernel i s) := by
        have hcont : Continuous q := (G.player_action_value_continuity_and_bound κ i).2.2.2.1 s
        exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_sub hqi (integrable_const _)] at hmarg
      simp only [integral_const, probReal_univ, one_smul] at hmarg
      have hq_int : ∫ b : A i, q b ∂κ.kernel i s = ∑ b : A i, π b * q b := by
        rw [integral_fintype hqi]
        exact Finset.sum_congr rfl fun b _ ↦ by
          rw [smul_eq_mul, Measure.real_def, hqre i s b]
      linarith
    have hgibbs := (gibbs_variational_identity_and_unique_min hτ q π
      (fun b ↦ (hπ.1 b).le) hπ.2).2.2.mpr rfl
    have hbias := soft_min_nonexpansive_and_bias_bound hτ q q
    have hent_bd : -τ * negEntropy π ≤ τ * Real.log (Fintype.card (A i)) := by
      have h0 := (gibbs_variational_identity_and_unique_min hτ (fun _ : A i ↦ (0 : ℝ)) π
        (fun b ↦ (hπ.1 b).le) hπ.2).2.1
      have hsm0 : softMin τ (fun _ : A i ↦ (0 : ℝ)) = -τ * Real.log (Fintype.card (A i)) := by
        dsimp only [softMin]; simp
      simp only [mul_zero, Finset.sum_const_zero, zero_add, hsm0] at h0
      linarith
    have hmin_le : univ.inf' univ_nonempty q ≤ q a := Finset.inf'_le q (mem_univ a)
    dsimp only [playerAdvantage]
    rw [hval_eq]
    linarith [hgibbs, hbias.2.1, hmin_le, hent_bd]
  refine ⟨hadv_bd, ?_⟩
  have hlog_nn : 0 ≤ τ * Real.log (Fintype.card (A i)) :=
    mul_nonneg hτ.le (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A i)))
  exact (G.policy_space_nash_gap_bound_from_advantage μ₀ κ hlog_nn).1 i
    fun s a _ ↦ by simpa only [neg_mul] using hadv_bd s a

end EntropyRegularized

end OptimizationDynamics.GeneralMarkovGame
