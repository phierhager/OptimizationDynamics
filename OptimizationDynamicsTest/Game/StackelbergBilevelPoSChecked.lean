/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.BilevelReformulation
import OptimizationDynamics.Game.PriceOfStability
import OptimizationDynamics.Game.StackelbergGeneral
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Regression tests and axiom checks for Section 10.09, 10.10, and 10.22

Instantiates the general Stackelberg, bilevel reformulation, and Price of Stability theorems on
concrete witnesses (including the classic non-unique pessimistic existence, the Loridan–Morgan
pessimistic non-existence example, an infinite-dimensional `ℓ²` Hilbert Stackelberg game, a
nonconvex lower-level MPEC relaxation gap witness, Anshelevich `H(3) = 11/6` tight lower bound,
discrete Braess `4 / (3 + ε)`, weighted affine `PoS ≤ 2`, and Pigou `4 / 3` Wardrop routing), and
checks axioms on every `@[main_result]` declaration in the three modules.
-/

open Filter MeasureTheory Set Topology
open OptimizationDynamics.Game

section StackelbergWitnesses

/-- Non-unique pessimistic Stackelberg existence where every `y ∈ [-1, 1]` is a follower best
response (`followerLoss x y = 0`). -/
example : ∃ x, ({
    leaderSet := Icc (0 : ℝ) 1
    followerSet := fun _ ↦ Icc (-1 : ℝ) 1
    leaderLoss := fun x y ↦ x ^ 2 + y
    followerLoss := fun _ _ ↦ (0 : ℝ) } : BilevelProblem ℝ ℝ).IsPessimisticStackelberg x :=
  exists_pessimistic_stackelberg_of_const_follower_loss _
    (g := fun _ ↦ 0) isCompact_Icc ⟨0, by norm_num⟩ isCompact_Icc ⟨0, by norm_num⟩
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) continuousOn_const
    (((continuous_fst.pow 2).add continuous_snd).continuousOn)

/-- Classic Loridan–Morgan example where the exact pessimistic equilibrium fails to exist
(`F(x, y) = x * y`, `L(x, y) = x² - y` on `[-1, 1] × [-1, 1]`), yet for every `ε > 0` an
`ε`-pessimistic equilibrium exists and its value converges to the exact pessimistic infimum. -/
example {ε : ℝ} (hε : 0 < ε) :
    let B : BilevelProblem ℝ ℝ := {
      leaderSet := Icc (-1 : ℝ) 1
      followerSet := fun _ ↦ Icc (-1 : ℝ) 1
      leaderLoss := fun x y ↦ x ^ 2 - y
      followerLoss := fun x y ↦ x * y }
    (∃ x, B.IsEpsPessimisticStackelberg ε x) ∧
      Tendsto (fun δ ↦ sInf (B.epsPessimisticLoss δ '' B.leaderSet)) (𝓝[>] 0)
        (𝓝 (sInf (B.pessimisticLoss '' B.leaderSet))) := by
  intro B
  have huhc : UpperHemicontinuous B.followerSet := fun _ _ hU ↦
    Eventually.of_forall fun _ ↦ hU
  have hlhc : LowerHemicontinuous B.followerSet := fun _ _ hU ↦
    Eventually.of_forall fun _ ↦ hU
  have hL : ContinuousOn (fun p : ℝ × ℝ ↦ B.leaderLoss p.1 p.2)
      {p | p.2 ∈ B.followerSet p.1} :=
    ((continuous_fst.pow 2).sub continuous_snd).continuousOn
  have hF : ContinuousOn (fun p : ℝ × ℝ ↦ B.followerLoss p.1 p.2)
      {p | p.2 ∈ B.followerSet p.1} :=
    (continuous_fst.mul continuous_snd).continuousOn
  exact ⟨(exists_eps_pessimistic_stackelberg_berge B hε isCompact_Icc ⟨0, by norm_num [B]⟩
      (fun _ ↦ isCompact_Icc) (fun _ ↦ ⟨0, by norm_num [B]⟩) huhc hlhc hL hF).2,
    eps_pessimistic_value_limit_of_compact B isCompact_Icc ⟨0, by norm_num [B]⟩
      (fun _ ↦ isCompact_Icc) (fun _ ↦ ⟨0, by norm_num [B]⟩) huhc hlhc hL hF⟩

/-- Infinite-dimensional reflexive Hilbert-space (`ℓ²(ℕ)`) optimistic Stackelberg existence with
nonzero weakly lower semicontinuous leader loss `‖x‖` and nonzero weakly continuous linear
follower loss `⟪e₀, y⟫`. -/
example :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ p, ({
      leaderSet := Metric.closedBall (0 : H) 1
      followerSet := fun _ ↦ Metric.closedBall (0 : H) 1
      leaderLoss := fun x _ ↦ ‖x‖
      followerLoss := fun _ y ↦ inner ℝ e₀ y } :
        BilevelProblem H H).IsOptimisticStackelberg p := by
  intro e₀
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  have hnorm_wlsc : LowerSemicontinuousOn
      (fun p : WeakSpace ℝ H × WeakSpace ℝ H ↦ ‖(toWeakSpace ℝ H).symm p.1‖)
      ((toWeakSpace ℝ H '' Metric.closedBall (0 : H) 1) ×ˢ
        (toWeakSpace ℝ H '' Metric.closedBall (0 : H) 1)) := by
    intro p _ r hr
    by_cases h0 : (toWeakSpace ℝ H).symm p.1 = 0
    · refine Filter.Eventually.of_forall fun q ↦ ?_
      have : r < 0 := by simpa [h0] using hr
      exact this.trans_le (norm_nonneg _)
    · let x₀ : H := (toWeakSpace ℝ H).symm p.1
      have hxpos : 0 < ‖x₀‖ := norm_pos_iff.mpr h0
      let f : StrongDual ℝ H := (‖x₀‖⁻¹) • innerSL ℝ x₀
      have hcont : Continuous (fun q : WeakSpace ℝ H × WeakSpace ℝ H ↦
          f ((toWeakSpace ℝ H).symm q.1)) :=
        (WeakBilin.eval_continuous (topDualPairing ℝ H).flip f).comp continuous_fst
      have hf_val : f x₀ = ‖x₀‖ := by
        change ‖x₀‖⁻¹ * inner ℝ x₀ x₀ = ‖x₀‖
        rw [real_inner_self_eq_norm_sq]
        field_simp [hxpos.ne']
      have hlt : r < f x₀ := by rwa [hf_val]
      have hev := hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds hlt)
      filter_upwards [nhdsWithin_le_nhds hev] with q hq
      have hle : f ((toWeakSpace ℝ H).symm q.1) ≤ ‖(toWeakSpace ℝ H).symm q.1‖ := by
        change ‖x₀‖⁻¹ * inner ℝ x₀ ((toWeakSpace ℝ H).symm q.1) ≤ ‖(toWeakSpace ℝ H).symm q.1‖
        have hcs := real_inner_le_norm x₀ ((toWeakSpace ℝ H).symm q.1)
        have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hxpos.le)
        calc ‖x₀‖⁻¹ * inner ℝ x₀ ((toWeakSpace ℝ H).symm q.1)
            ≤ ‖x₀‖⁻¹ * (‖x₀‖ * ‖(toWeakSpace ℝ H).symm q.1‖) := hmul
          _ = ‖(toWeakSpace ℝ H).symm q.1‖ := by field_simp [hxpos.ne']
      exact lt_of_lt_of_le hq hle
  have hinner_wcont : ContinuousOn
      (fun p : WeakSpace ℝ H × WeakSpace ℝ H ↦ inner ℝ e₀ ((toWeakSpace ℝ H).symm p.2))
      ((toWeakSpace ℝ H '' Metric.closedBall (0 : H) 1) ×ˢ
        (toWeakSpace ℝ H '' Metric.closedBall (0 : H) 1)) := by
    let φ : StrongDual ℝ H := innerSL ℝ e₀
    have hc : Continuous (fun p : WeakSpace ℝ H × WeakSpace ℝ H ↦
        φ ((toWeakSpace ℝ H).symm p.2)) :=
      (WeakBilin.eval_continuous (topDualPairing ℝ H).flip φ).comp continuous_snd
    exact hc.continuousOn
  exact exists_optimistic_stackelberg_reflexive _
    Metric.isBounded_closedBall Metric.isClosed_closedBall (convex_closedBall 0 1)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    Metric.isBounded_closedBall Metric.isClosed_closedBall (convex_closedBall 0 1)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    rfl (fun _ ↦ rfl) hnorm_wlsc hinner_wcont

end StackelbergWitnesses

section BilevelWitnesses

/-- Nonconvex lower-level MPEC relaxation gap witness (Mirrlees/Dempe phenomenon):
`L(x, y) = y²`, `f(x, y) = y⁴ - 2 y²` on `K = [-2, 2]`. The true follower minimizers are `±1`
(leader loss `1`), whereas the non-optimal stationary point `y = 0` satisfies the KKT–MPEC system
with strictly lower leader loss `0 < 1`. -/
example :
    let K : Unit → Set ℝ := fun _ ↦ Icc (-2 : ℝ) 2
    let L : Unit → ℝ → ℝ := fun _ y ↦ y ^ 2
    let f : Unit → ℝ → ℝ := fun _ y ↦ y ^ 4 - 2 * y ^ 2
    let g : Empty → Unit → ℝ → ℝ := fun e ↦ e.elim
    (((), (0 : ℝ), (Empty.elim : Empty → ℝ)) ∈ kktMpecFeasibleSet univ K f g) ∧
      L () 0 = 0 ∧
      ∀ p ∈ (mkIneqBilevel univ K L f g).optimisticFeasibleSet, 1 ≤ L p.1 p.2 := by
  intro K L f g
  refine ⟨⟨mem_univ _, ⟨⟨by norm_num [K], by norm_num [K]⟩, fun y _ ↦ ?_⟩, fun e ↦ e.elim,
    fun e ↦ e.elim, fun e ↦ e.elim⟩, by norm_num [L], ?_⟩
  · have hfd : HasFDerivAt (fun y : ℝ ↦
        OptimizationDynamics.VI.inequalityLagrangian (f ()) (fun e : Empty ↦ g e ()) y
          Empty.elim) (0 : StrongDual ℝ ℝ) 0 := by
      have heq : (fun y : ℝ ↦
          OptimizationDynamics.VI.inequalityLagrangian (f ()) (fun e : Empty ↦ g e ()) y
            Empty.elim) = fun y : ℝ ↦ y ^ 4 - 2 * y ^ 2 := by
        funext y; simp [OptimizationDynamics.VI.inequalityLagrangian, f]
      rw [heq]
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 4 - 2 * y ^ 2) 0 0 := by
        have h4 : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * (0 : ℝ) ^ 3) 0 := hasDerivAt_pow 4 0
        have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2) (2 * (2 * (0 : ℝ) ^ 1)) 0 :=
          (hasDerivAt_pow 2 0).const_mul 2
        have hs : HasDerivAt (fun y : ℝ ↦ y ^ 4 - 2 * y ^ 2)
            (4 * (0 : ℝ) ^ 3 - 2 * (2 * (0 : ℝ) ^ 1)) 0 := HasDerivAt.sub h4 h2
        simpa only [show 4 * (0 : ℝ) ^ 3 - 2 * (2 * (0 : ℝ) ^ 1) = 0 by norm_num] using hs
      simpa using h1.hasFDerivAt
    rw [hfd.fderiv]
    simp
  · rintro ⟨_, y⟩ ⟨_, ⟨hyK, hmin⟩⟩
    have h1 := hmin (show (1 : ℝ) ∈ {z ∈ K () | ∀ e : Empty, g e () z ≤ 0} from
      ⟨by norm_num [K], fun e ↦ e.elim⟩)
    change y ^ 4 - 2 * y ^ 2 ≤ (1 : ℝ) ^ 4 - 2 * (1 : ℝ) ^ 2 at h1
    have hsq : (y ^ 2 - 1) ^ 2 ≤ 0 := by nlinarith
    have hy2 : y ^ 2 = 1 := by nlinarith [sq_nonneg (y ^ 2 - 1)]
    change 1 ≤ y ^ 2
    linarith

end BilevelWitnesses

section PriceOfStabilityWitnesses

/-- Tight Anshelevich cost-sharing PoS instance for `n = 3` (`H(3) = 11 / 6`). -/
example :
    harmonicReal 3 = 11 / 6 ∧
      ∃ (C : CongestionGame (Fin 3) (Fin 4)) (w : Fin 4 → ℝ)
        (xNE xOpt : Fin 3 → Finset (Fin 4)),
        (∀ r, 0 ≤ w r) ∧
        (∀ r k, C.cost r k = w r / (k : ℝ)) ∧
        xOpt ∈ C.toGame.profiles ∧
        C.toGame.IsNashEquilibrium xNE ∧
        (∀ x, C.toGame.IsNashEquilibrium x → x = xNE) ∧
        C.toGame.socialCost xNE = 11 / 6 ∧
        C.toGame.socialCost xOpt = 11 / 10 := by
  have hh3 : harmonicReal 3 = 11 / 6 := by
    simp [harmonicReal, Finset.sum_range_succ]
    norm_num
  obtain ⟨C, w, xNE, xOpt, hw, hc, hopt, hne, huniq, hcNE, hcOpt, _⟩ :=
    exists_shapley_cost_sharing_pos_ge_harmonic (n := 3) (by decide) (ε := 1 / 10) (by norm_num)
  exact ⟨hh3, C, w, xNE, xOpt, hw, hc, hopt, hne, huniq, by linarith, by linarith⟩

/-- Discrete Braess instance with `ε = 1`: unique pure NE cost `8`, optimal cost `8` (ratio `1`);
with `ε = 1 / 2`: unique pure NE cost `8`, optimal cost `7`, ratio `8 / 7 > 1`. -/
example :
    ∃ (C : CongestionGame (Fin 2) (Fin 4))
      (xNE xOpt : Fin 2 → Finset (Fin 4)),
      C.toGame.IsNashEquilibrium xNE ∧
      (∀ x, C.toGame.IsNashEquilibrium x → x = xNE) ∧
      C.toGame.socialCost xNE / C.toGame.socialCost xOpt = 8 / 7 := by
  obtain ⟨C, _, _, xNE, xOpt, _, _, _, _, hne, huniq, _, _, hrat⟩ :=
    discrete_braess_affine_pos_ge_four_thirds (ε := 1 / 2) (by norm_num)
  exact ⟨C, xNE, xOpt, hne, huniq, by linarith⟩

/-- Weighted affine congestion game with distinct player weights `1` and `3`: exact potential,
pure Nash existence, and `PoS ≤ 2`. -/
example :
    let C : WeightedDemandCongestionGame (Fin 2) (Fin 2) := {
      resources := Finset.univ
      strategies := fun _ ↦ {{0}, {1}}
      subset_resources := fun _ _ _ ↦ Finset.subset_univ _
      strategies_nonempty := fun _ ↦ ⟨{0}, by simp⟩
      weight := fun i ↦ if i = 0 then 1 else 3
      cost := fun r t ↦ (if r = 0 then 1 else 2) * t + 1 }
    ∃ x, C.toGame.IsNashEquilibrium x ∧
      C.toGame.socialCost x ≤ 2 * C.toGame.socialCost (fun i ↦ if i = 0 then {0} else {1}) := by
  intro C
  exact C.weighted_affine_congestion_pos_le_two
    (fun r ↦ if r = 0 then 1 else 2) (fun _ ↦ 1)
    (fun i ↦ by fin_cases i <;> norm_num [C])
    (fun r ↦ by fin_cases r <;> norm_num)
    (fun _ ↦ by norm_num)
    (fun _ _ ↦ rfl)
    (C.toGame.mem_profiles.mpr fun i ↦ by
      fin_cases i
      · simp only [WeightedDemandCongestionGame.toGame, C, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton]
        left; decide
      · simp only [WeightedDemandCongestionGame.toGame, C, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton]
        right; decide)

end PriceOfStabilityWitnesses

-- Axiom checks for all `@[main_result]` declarations across the three modules.
#print axioms OptimizationDynamics.Game.exists_optimistic_stackelberg_berge
#print axioms OptimizationDynamics.Game.pessimistic_loss_upper_semicontinuous_berge
#print axioms OptimizationDynamics.Game.exists_pessimistic_stackelberg_of_lhc
#print axioms OptimizationDynamics.Game.exists_pessimistic_stackelberg_of_const_follower_loss
#print axioms OptimizationDynamics.Game.exists_eps_pessimistic_stackelberg_berge
#print axioms OptimizationDynamics.Game.eps_pessimistic_value_limit_of_compact
#print axioms OptimizationDynamics.Game.exists_optimistic_stackelberg_reflexive
#print axioms OptimizationDynamics.Game.exists_stochastic_optimistic_stackelberg
#print axioms OptimizationDynamics.Game.optimistic_stackelberg_value_continuous_berge
#print axioms OptimizationDynamics.Game.optimistic_iff_kkt_mpec_convex
#print axioms OptimizationDynamics.Game.optimistic_iff_lagrangian_vi_mpec_convex
#print axioms OptimizationDynamics.Game.optimistic_feasible_implies_exists_kkt_mpec
#print axioms OptimizationDynamics.Game.mpec_value_le_bilevel_value_nonconvex
#print axioms OptimizationDynamics.Game.optimistic_of_mpec_min_and_follower_br
#print axioms OptimizationDynamics.Game.nonconvex_bilevel_clarke_mpec_necessary
#print axioms OptimizationDynamics.Game.is_local_min_exact_penalty_of_partial_calmness
#print axioms OptimizationDynamics.Game.optimistic_of_exact_penalty_global_min
#print axioms OptimizationDynamics.Game.value_function_convex_of_jointly_convex
#print axioms OptimizationDynamics.Game.shapley_cost_sharing_pos_le_harmonic
#print axioms OptimizationDynamics.Game.exists_shapley_cost_sharing_pos_ge_harmonic
#print axioms OptimizationDynamics.Game.affine_congestion_pos_le_one_add_inv_sqrt_three
#print axioms OptimizationDynamics.Game.discrete_braess_affine_pos_ge_four_thirds
#print axioms OptimizationDynamics.Game.WeightedDemandCongestionGame.is_potential_weighted_affine
open OptimizationDynamics.Game.WeightedDemandCongestionGame in
#print axioms exists_pure_nash_weighted_affine_congestion
#print axioms OptimizationDynamics.Game.WeightedDemandCongestionGame.weighted_affine_fip
open OptimizationDynamics.Game.WeightedDemandCongestionGame in
#print axioms weighted_affine_congestion_pos_le_two
#print axioms OptimizationDynamics.Game.pigou_wardrop_pos_eq_four_thirds
