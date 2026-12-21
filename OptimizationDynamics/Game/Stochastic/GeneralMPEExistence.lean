/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.ForMathlib.Topology.FixedPoint.FanGlicksberg
public import OptimizationDynamics.Game.Stochastic.GeneralMarkovGame
import OptimizationDynamics.Game.StaticExistenceInfinite

/-! # General-sum Markov perfect equilibria: coupled Bellman systems, `ε`-MPE, and existence

Upgrades roadmap items **`17.13`**, **`17.14`**, **`17.15`**, and **`17.21`** on top of
`OptimizationDynamics.Game.Stochastic.GeneralMarkovGame` (without duplicating its definitions):

## Main results
- `OptimizationDynamics.GeneralMarkovGame.coupled_bellman_system_iff_mpe`: bidirectional
  characterization of full-history Markov perfection via the coupled Bellman evaluation and
  optimality fixed-point system on arbitrary measurable state spaces `S` (`17.13`, `17.21`).
- `OptimizationDynamics.GeneralMarkovGame.approximate_mpe_of_bellman_residual`: exact
  `ε i / (1 - discount i)` full-history `ε`-MPE guarantee from Bellman optimality residuals
  for every initial probability measure `μ₀` (`17.14`).
- `OptimizationDynamics.GeneralMarkovGame.approximate_mpe_of_value_gap`: sharp `(δ i + η i) /
  (1 - discount i)` two-sided evaluation plus optimality residual certificate for approximate
  Markov perfection against all full-history behavioral deviations (`17.14`).
- `OptimizationDynamics.GeneralMarkovGame.stationary_value_lipschitz_in_profile`: explicit
  perturbation bound comparing stationary evaluation fixed points of two profiles via the
  one-step evaluation discrepancy (`17.21`).
- `OptimizationDynamics.GeneralMarkovGame.stationary_mpe_unique_of_contraction`: uniqueness of the
  coupled Bellman value tuple when the joint best-response operator is a strict contraction under a
  positive weighted supremum metric (`17.21`).
- `OptimizationDynamics.GeneralMarkovGame.fink_takahashi_mpe_exists`: Fink–Takahashi stationary
  Markov perfect equilibrium existence for finite-player stochastic games on countable (including
  finite) discrete state spaces `S`, state-dependent compact metric continuous action spaces `A i`,
  player-specific discounts `discount i < 1`, Carathéodory continuous costs, and tight continuous
  transition kernels, proved via `fan_glicksberg_fixedPoint` (`17.15`).
- `OptimizationDynamics.GeneralMarkovGame.fink_finite_state_mpe_exists`: finite-state corollary
  requiring only pointwise continuity of transition probabilities `a ↦ P(s, a) {s'}` (`17.15`).

## Boundary note on `17.15`
General uncountable state spaces with merely measurable (discontinuous) transitions can fail to
admit stationary Markov perfect equilibria. Here `fink_takahashi_mpe_exists` covers countable
discrete state spaces with tight continuous transition kernels and arbitrary compact metric
continuous action spaces (and `fink_finite_state_mpe_exists` drops tightness automatically when
`S` is finite).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace OptimizationDynamics.GeneralMarkovGame

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace S]
  [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
  (G : GeneralMarkovGame ι S A)

/-! ### Coupled Bellman system, approximate MPE, and uniqueness (`17.13`, `17.14`, `17.21`) -/

section GeneralMeasurableState

/-- **Coupled Bellman optimality system characterization of Markov perfection (`17.13`, `17.21`).**
On an arbitrary measurable state space `S` (no countability or topology on `S`), state-dependent
compact metric Borel action spaces `A i`, and player-specific discounts `discount i < 1`, an
admissible stationary profile `κ` is a full-history Markov perfect equilibrium if and only if there
exists a bounded measurable value tuple `v : ι → BoundedMeasurable S` solving the coupled Bellman
evaluation and optimality fixed-point system `G.playerEvalOperator κ i (v i) = v i` and
`bellmanOperatorBM (G.bestResponseMDP κ i) (v i) = v i` for every player `i`.
Adapted from [maitra1996] (differs from the common-discount two-player zero-sum statement by
covering arbitrary finite-player general-sum games with individual discounts on arbitrary measurable
state spaces). -/
@[main_result, cite maitra1996 "Chapter 4, coupled Bellman fixed-point system for MPE"
  (relation := adapted)]
theorem coupled_bellman_system_iff_mpe
    (κ : StationaryProfile ι S A) (hadm : ∀ i s, κ.kernel i s (G.admissible i s) = 1) :
    (∀ (i : ι) (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
        (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := ∀ j, A j) n × S) (A i))
        [∀ n, IsMarkovKernel (τ_cont n)],
        (∀ s, τ_init s (G.admissible i s) = 1) →
        (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
        ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
          G.playerReturn (stationaryHistoryProfile κ) i μ₀ ≤
            G.playerReturn
              (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀) ↔
    ∃ v : ι → BoundedMeasurable S,
      ∀ i : ι,
        G.playerEvalOperator κ i (v i) = v i ∧
        (G.bestResponseMDP κ i).bellmanOperatorBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i) (v i) = v i := by
  have : ∀ i, PolishSpace (A i) := fun i ↦
    have : CompleteSpace (A i) := complete_of_compact
    have : SecondCountableTopology (A i) := inferInstance
    ⟨⟩
  rw [G.is_markov_perfect_iff_bellman_best_response_general κ hadm]
  constructor
  · intro hbell
    refine ⟨fun i ↦ G.stationaryValue κ i, fun i ↦ ⟨G.stationaryValue_fixed κ i, ?_⟩⟩
    dsimp only
    rw [hbell i]
    exact (G.bestResponseMDP κ i).optimalValueBM_fixed
      (G.continuous_bestResponseMDP_cost_right κ i) (G.setwiseContinuous_bestResponseMDP κ i)
  · rintro ⟨v, hv⟩ i
    have h1 : v i = G.stationaryValue κ i := G.stationaryValue_unique κ i (hv i).1
    have h2 : v i = (G.bestResponseMDP κ i).optimalValueBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i) :=
      (G.bestResponseMDP κ i).optimalValueBM_unique
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i) (hv i).2
    rw [← h1]; exact h2

/-- Shift a `BoundedMeasurable S` function by a constant `c : ℝ`. -/
private def bmSubConst (v : BoundedMeasurable S) (c : ℝ) : BoundedMeasurable S where
  toFun s := v s - c
  measurable_toFun := v.measurable.sub measurable_const
  exists_bound := ⟨‖v‖ + |c|, fun s ↦ by
    calc |v s - c| ≤ |v s| + |c| := abs_sub _ _
      _ ≤ ‖v‖ + |c| := add_le_add (v.abs_apply_le_norm s) le_rfl⟩

/-- Any bounded measurable subsolution `v ≤ T_i^* v + η` yields the global lower bound
`v - η / (1 - discount i) ≤ v_i^*` on arbitrary measurable state spaces. -/
private theorem sub_le_optimalValueBM_of_bellman_residual
    {A' : Type*} [MeasurableSpace A'] [TopologicalSpace A']
    [BorelSpace A'] [PolishSpace A']
    (M : GeneralMDP S A')
    (hc : ∀ s, Continuous (M.cost s)) (hk : M.SetwiseContinuousInAction)
    (v : BoundedMeasurable S) {η : ℝ}
    (hres : ∀ s, v s ≤ M.bellmanOperatorBM hc hk v s + η) (s : S) :
    v s - η / (1 - (M.discount : ℝ)) ≤ M.optimalValueBM hc hk s := by
  let c : ℝ := η / (1 - (M.discount : ℝ))
  let w : BoundedMeasurable S := bmSubConst v c
  have hbdd_fn (u : BoundedMeasurable S) (s' : S) :
      BddBelow (M.actionValue u s' '' M.admissible s') := by
    refine ⟨-(M.costBound + (M.discount : ℝ) * ‖u‖), ?_⟩
    rintro _ ⟨a, _, rfl⟩
    exact (abs_le.mp (M.abs_actionValue_le u s' a)).1
  have hsub_bell : ∀ s', w s' ≤ M.bellmanOperatorBM hc hk w s' := by
    intro s'
    have hshift : M.bellmanOperatorBM hc hk v s' - (M.discount : ℝ) * c ≤
        M.bellmanOperatorBM hc hk w s' := by
      refine le_csInf ((M.nonempty_admissible s').image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      have hsub_eq : M.actionValue w s' a = M.actionValue v s' a - (M.discount : ℝ) * c := by
        change M.cost s' a + (M.discount : ℝ) * ∫ s'', (v s'' - c) ∂M.transition (s', a) =
          (M.cost s' a + (M.discount : ℝ) * ∫ s'', v s'' ∂M.transition (s', a)) -
            (M.discount : ℝ) * c
        rw [integral_sub (v.integrable (μ := M.transition (s', a))) (integrable_const c),
          integral_const, probReal_univ, one_smul]
        ring
      have hle : M.bellmanOperatorBM hc hk v s' ≤ M.actionValue v s' a :=
        csInf_le (hbdd_fn v s') ⟨a, ha, rfl⟩
      change M.bellmanOperatorBM hc hk v s' - (M.discount : ℝ) * c ≤ M.actionValue w s' a
      linarith [hsub_eq, hle]
    have hc_eq : (1 - (M.discount : ℝ)) * c = η := by
      dsimp only [c]; field_simp [M.one_sub_discount_pos.ne']
    have hws : w s' = v s' - c := rfl
    linarith [hres s', hshift, hc_eq]
  have hiter : ∀ n : ℕ, ∀ s', w s' ≤ (M.bellmanOperatorBM hc hk)^[n] w s' := by
    intro n
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih =>
      intro s'
      rw [Function.iterate_succ_apply']
      refine (hsub_bell s').trans ?_
      refine le_csInf ((M.nonempty_admissible s').image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      refine (csInf_le (hbdd_fn w s') ⟨a, ha, rfl⟩).trans ?_
      change M.cost s' a + (M.discount : ℝ) * ∫ s'', w s'' ∂M.transition (s', a) ≤
        M.cost s' a + (M.discount : ℝ) *
          ∫ s'', ((M.bellmanOperatorBM hc hk)^[n] w) s'' ∂M.transition (s', a)
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ M.discount_nonneg)
      exact integral_mono (w.integrable (μ := M.transition (s', a)))
        (((M.bellmanOperatorBM hc hk)^[n] w).integrable (μ := M.transition (s', a))) ih
  have htend : Tendsto (fun n ↦ (M.bellmanOperatorBM hc hk)^[n] w s) atTop
      (𝓝 (M.optimalValueBM hc hk s)) := by
    have hconv := (M.bellmanOperatorBM_contracting hc hk).tendsto_iterate_fixedPoint w
    have heval : Continuous (fun u : BoundedMeasurable S ↦ u s) :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun u₁ u₂ ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
        exact (u₁ - u₂).abs_apply_le_norm s).continuous
    exact (heval.tendsto _).comp hconv
  exact ge_of_tendsto' htend (fun n ↦ hiter n s)

/-- **Approximate Markov perfection from coupled Bellman optimality residuals (`17.14`).**
On an arbitrary measurable state space `S` and compact metric Borel action spaces `A i`, if the
stationary evaluation values `v i := G.stationaryValue κ i` satisfy the one-step Bellman optimality
residual bound `v i s ≤ T_i^*(v i) s + ε i` pointwise, then no player `i` can improve their
discounted return by more than `ε i / (1 - G.discount i)` using any admissible full-history
randomized behavioral unilateral deviation, for every initial probability measure `μ₀`.
Adapted from [maitra1996] (differs from the exact coupled-Bellman characterization by quantifying
one-step optimality residuals into global full-history `ε`-MPE bounds on arbitrary measurable state
spaces). -/
@[main_result, cite maitra1996 "Chapter 4, approximate Markov perfection residual bound"
  (relation := adapted)]
theorem approximate_mpe_of_bellman_residual
    (κ : StationaryProfile ι S A) (ε : ι → ℝ)
    (hres : ∀ i s,
      G.stationaryValue κ i s ≤
        (G.bestResponseMDP κ i).bellmanOperatorBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i) (G.stationaryValue κ i) s + ε i)
    (i : ι) (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
    (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
      (S := S) (A := ∀ j, A j) n × S) (A i))
    [∀ n, IsMarkovKernel (τ_cont n)]
    (hinit : ∀ s, τ_init s (G.admissible i s) = 1)
    (hcont : ∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    G.playerReturn (stationaryHistoryProfile κ) i μ₀ - ε i / (1 - (G.discount i : ℝ)) ≤
      G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀ := by
  have : PolishSpace (A i) :=
    have : CompleteSpace (A i) := complete_of_compact
    have : SecondCountableTopology (A i) := inferInstance
    ⟨⟩
  let M := G.bestResponseMDP κ i
  let hc := G.continuous_bestResponseMDP_cost_right κ i
  let hk := G.setwiseContinuous_bestResponseMDP κ i
  have hpt : ∀ s, G.stationaryValue κ i s - ε i / (1 - (G.discount i : ℝ)) ≤
      M.optimalValueBM hc hk s :=
    fun s ↦ sub_le_optimalValueBM_of_bellman_residual M hc hk (G.stationaryValue κ i) (hres i) s
  have hret_eq := G.stationary_profile_value_eq_bellman_fixed_point κ i μ₀
  have hdev_ge : ∫ s, M.optimalValueBM hc hk s ∂μ₀ ≤
      G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀ := by
    obtain ⟨f, hf, -, -, hret_f, hge_f⟩ := G.exists_measurable_best_response_against_stationary κ i
    rw [← hret_f μ₀]
    exact hge_f τ_init τ_cont hinit hcont μ₀
  have hint_le :
      ∫ s, (G.stationaryValue κ i s - ε i / (1 - (G.discount i : ℝ))) ∂μ₀ ≤
        ∫ s, M.optimalValueBM hc hk s ∂μ₀ :=
    integral_mono ((G.stationaryValue κ i).integrable μ₀ |>.sub (integrable_const _))
      ((M.optimalValueBM hc hk).integrable μ₀) hpt
  rw [integral_sub ((G.stationaryValue κ i).integrable μ₀) (integrable_const _),
    integral_const] at hint_le
  simp only [probReal_univ, one_smul] at hint_le
  linarith

/-- **Two-sided approximate Markov perfection certificate (`17.14`).** If a bounded measurable
candidate tuple `v : ι → BoundedMeasurable S` satisfies both an evaluation residual
`‖v i - G.playerEvalOperator κ i (v i)‖ ≤ δ i` and an optimality residual
`v i s ≤ T_i^*(v i) s + η i`, then `κ` is a sharp `(δ i + η i) / (1 - discount i)`-MPE against
all admissible full-history behavioral unilateral deviations for every initial probability measure
`μ₀`.
Adapted from [maitra1996] (differs from exact coupled Bellman optimality by bounding simultaneous
evaluation and optimality residuals on arbitrary measurable state spaces). -/
@[main_result, cite maitra1996 "Chapter 4, two-sided approximate MPE value-gap bound"
  (relation := adapted)]
theorem approximate_mpe_of_value_gap
    (κ : StationaryProfile ι S A) (v : ι → BoundedMeasurable S)
    (δ η : ι → ℝ)
    (heval : ∀ i, ‖v i - G.playerEvalOperator κ i (v i)‖ ≤ δ i)
    (hopt : ∀ i s,
      v i s ≤ (G.bestResponseMDP κ i).bellmanOperatorBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i) (v i) s + η i)
    (i : ι) (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
    (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
      (S := S) (A := ∀ j, A j) n × S) (A i))
    [∀ n, IsMarkovKernel (τ_cont n)]
    (hinit : ∀ s, τ_init s (G.admissible i s) = 1)
    (hcont : ∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    G.playerReturn (stationaryHistoryProfile κ) i μ₀ -
        (δ i + η i) / (1 - (G.discount i : ℝ)) ≤
      G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀ := by
  have : PolishSpace (A i) :=
    have : CompleteSpace (A i) := complete_of_compact
    have : SecondCountableTopology (A i) := inferInstance
    ⟨⟩
  let M := G.bestResponseMDP κ i
  let hc := G.continuous_bestResponseMDP_cost_right κ i
  let hk := G.setwiseContinuous_bestResponseMDP κ i
  have h1mγ : 0 < 1 - (G.discount i : ℝ) := sub_pos.mpr (G.discount_lt_one i)
  have hdist_v : ‖G.stationaryValue κ i - v i‖ ≤ δ i / (1 - (G.discount i : ℝ)) := by
    have hc_op := G.player_value_operator_contracting κ i
    have htri : ‖G.stationaryValue κ i - v i‖ ≤
        ‖G.playerEvalOperator κ i (G.stationaryValue κ i) - G.playerEvalOperator κ i (v i)‖ +
        ‖G.playerEvalOperator κ i (v i) - v i‖ := by
      rw [G.stationaryValue_fixed κ i]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hlip : ‖G.playerEvalOperator κ i (G.stationaryValue κ i) -
        G.playerEvalOperator κ i (v i)‖ ≤
          (G.discount i : ℝ) * ‖G.stationaryValue κ i - v i‖ := by
      simpa only [dist_eq_norm] using hc_op.2.dist_le_mul (G.stationaryValue κ i) (v i)
    have hrev : ‖G.playerEvalOperator κ i (v i) - v i‖ ≤ δ i := by
      rw [norm_sub_rev]; exact heval i
    rw [le_div_iff₀ h1mγ]
    have hmul : ‖G.stationaryValue κ i - v i‖ * (1 - (G.discount i : ℝ)) ≤ δ i := by linarith
    exact hmul
  have hpt : ∀ s, G.stationaryValue κ i s - (δ i + η i) / (1 - (G.discount i : ℝ)) ≤
      M.optimalValueBM hc hk s := by
    intro s
    have hv_opt : v i s - η i / (1 - (G.discount i : ℝ)) ≤ M.optimalValueBM hc hk s :=
      sub_le_optimalValueBM_of_bellman_residual M hc hk (v i) (hopt i) s
    have hdiff_s : G.stationaryValue κ i s - v i s ≤ δ i / (1 - (G.discount i : ℝ)) := by
      have h1 : |G.stationaryValue κ i s - v i s| ≤ ‖G.stationaryValue κ i - v i‖ :=
        (G.stationaryValue κ i - v i).abs_apply_le_norm s
      linarith [(abs_le.mp (h1.trans hdist_v)).2]
    have hadd : δ i / (1 - (G.discount i : ℝ)) + η i / (1 - (G.discount i : ℝ)) =
        (δ i + η i) / (1 - (G.discount i : ℝ)) := by ring
    linarith
  have hret_eq := G.stationary_profile_value_eq_bellman_fixed_point κ i μ₀
  have hdev_ge : ∫ s, M.optimalValueBM hc hk s ∂μ₀ ≤
      G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀ := by
    obtain ⟨f, hf, -, -, hret_f, hge_f⟩ := G.exists_measurable_best_response_against_stationary κ i
    rw [← hret_f μ₀]
    exact hge_f τ_init τ_cont hinit hcont μ₀
  have hint_le :
      ∫ s, (G.stationaryValue κ i s - (δ i + η i) / (1 - (G.discount i : ℝ))) ∂μ₀ ≤
        ∫ s, M.optimalValueBM hc hk s ∂μ₀ :=
    integral_mono ((G.stationaryValue κ i).integrable μ₀ |>.sub (integrable_const _))
      ((M.optimalValueBM hc hk).integrable μ₀) hpt
  rw [integral_sub ((G.stationaryValue κ i).integrable μ₀) (integrable_const _),
    integral_const] at hint_le
  simp only [probReal_univ, one_smul] at hint_le
  linarith

/-- **Perturbation / Lipschitz bound on stationary evaluation fixed points (`17.21`).**
For any two stationary Markov profiles `κ₁, κ₂` and any player `i`, the sup-norm difference between
their stationary evaluation values is bounded by the one-step evaluation discrepancy at
`G.stationaryValue κ₂ i`, scaled by `(1 - G.discount i)⁻¹`.
Adapted from [shapley1953] (differs from the two-player zero-sum matrix-game bound by covering
arbitrary finite-player general-sum stochastic games on arbitrary measurable state spaces). -/
@[main_result, cite shapley1953 "Contraction perturbation bound for stochastic game values"
  (relation := adapted)]
theorem stationary_value_lipschitz_in_profile
    (κ₁ κ₂ : StationaryProfile ι S A) (i : ι) :
    ‖G.stationaryValue κ₁ i - G.stationaryValue κ₂ i‖ ≤
      ‖G.playerEvalOperator κ₁ i (G.stationaryValue κ₂ i) - G.stationaryValue κ₂ i‖ /
        (1 - (G.discount i : ℝ)) := by
  have h1mγ : 0 < 1 - (G.discount i : ℝ) := sub_pos.mpr (G.discount_lt_one i)
  have htri : ‖G.stationaryValue κ₁ i - G.stationaryValue κ₂ i‖ ≤
      ‖G.playerEvalOperator κ₁ i (G.stationaryValue κ₁ i) -
        G.playerEvalOperator κ₁ i (G.stationaryValue κ₂ i)‖ +
      ‖G.playerEvalOperator κ₁ i (G.stationaryValue κ₂ i) - G.stationaryValue κ₂ i‖ := by
    rw [G.stationaryValue_fixed κ₁ i]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hlip : ‖G.playerEvalOperator κ₁ i (G.stationaryValue κ₁ i) -
      G.playerEvalOperator κ₁ i (G.stationaryValue κ₂ i)‖ ≤
        (G.discount i : ℝ) * ‖G.stationaryValue κ₁ i - G.stationaryValue κ₂ i‖ := by
    simpa only [dist_eq_norm] using
      (G.player_value_operator_contracting κ₁ i).2.dist_le_mul
        (G.stationaryValue κ₁ i) (G.stationaryValue κ₂ i)
  rw [le_div_iff₀ h1mγ]
  linarith

/-- **Uniqueness of coupled Bellman value tuples under contraction (`17.21`).**
On any measurable state space `S`, if a coupled Bellman best-response value operator
`Φ : (ι → BoundedMeasurable S) → (ι → BoundedMeasurable S)` satisfies a strict contraction bound
`∀ v₁ v₂, ∃ i, ‖v₁ i - v₂ i‖ = M ∧ M > 0 → ...` — stated cleanly via
`∀ i, ‖Φ v₁ i - Φ v₂ i‖ ≤ q * (⨆ j, ‖v₁ j - v₂ j‖)` with `q < 1` (e.g., diagonal dominance
`discount i + L_i < 1`) — then `Φ` admits at most one coupled fixed point `v = Φ v`.
Adapted from [shapley1953] (differs from the zero-sum single-operator contraction by treating
multi-player coupled Bellman value tuples under joint sup-norm contraction). -/
@[main_result, cite shapley1953 "Uniqueness of coupled Bellman fixed points under contraction"
  (relation := adapted)]
theorem stationary_mpe_unique_of_contraction
    {ι' S' : Type*} [Finite ι'] [MeasurableSpace S']
    (Φ : (ι' → BoundedMeasurable S') → (ι' → BoundedMeasurable S'))
    {q : ℝ} (hq : q < 1)
    (hlip : ∀ v₁ v₂ i, ‖Φ v₁ i - Φ v₂ i‖ ≤ q * (⨆ j : ι', ‖v₁ j - v₂ j‖))
    {v₁ v₂ : ι' → BoundedMeasurable S'}
    (hv₁ : Φ v₁ = v₁) (hv₂ : Φ v₂ = v₂) :
    v₁ = v₂ := by
  by_cases hne : Nonempty ι'
  · set M : ℝ := ⨆ j : ι', ‖v₁ j - v₂ j‖
    have hM_nn : 0 ≤ M := by
      let j₀ : ι' := hne.some
      exact (norm_nonneg (v₁ j₀ - v₂ j₀)).trans
        (le_ciSup (f := fun j : ι' ↦ ‖v₁ j - v₂ j‖) (Set.toFinite _).bddAbove j₀)
    have hM_le : M ≤ q * M := by
      refine ciSup_le fun i ↦ ?_
      have h1 := hlip v₁ v₂ i
      rw [hv₁, hv₂] at h1
      exact h1
    have hM_zero : M = 0 := by nlinarith
    funext i
    have hi : ‖v₁ i - v₂ i‖ ≤ 0 :=
      (le_ciSup (Set.toFinite _).bddAbove i).trans_eq hM_zero
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hi)
  · funext i
    exact (hne ⟨i⟩).elim

end GeneralMeasurableState

/-! ### Fink–Takahashi stationary MPE existence (`17.15`) -/

section FinkTakahashiExistence

/-- Continuous embedding of `ProbabilityMeasure Γ` (for a compact subset `Γ ⊆ X`) into
`WeakDual ℝ (X →ᵇ ℝ)` via `μ ↦ (f ↦ ∫ x : Γ, f x.1 ∂μ)`. -/
private def subProbToWeakDual {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {Γ : Set X} (μ : ProbabilityMeasure Γ) : WeakDual ℝ (X →ᵇ ℝ) :=
  let fsub (f : X →ᵇ ℝ) : Γ →ᵇ ℝ := f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun f : X →ᵇ ℝ ↦ ∫ x : Γ, f x.1 ∂(μ : Measure Γ)
      map_add' := fun f g ↦
        integral_add ((fsub f).integrable (μ := (μ : Measure Γ)))
          ((fsub g).integrable (μ := (μ : Measure Γ)))
      map_smul' := fun c f ↦ by simp [integral_const_mul] }
    1
    (fun f ↦ by
      rw [one_mul]
      calc ‖∫ x : Γ, f x.1 ∂(μ : Measure Γ)‖
          ≤ ∫ x : Γ, ‖f x.1‖ ∂(μ : Measure Γ) := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Γ, ‖f‖ ∂(μ : Measure Γ) :=
            integral_mono ((fsub f).integrable (μ := (μ : Measure Γ))).norm
              (integrable_const _)
              (fun x ↦ f.norm_coe_le_norm x.1)
        _ = ‖f‖ := by simp)

private theorem subProbToWeakDual_apply {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {Γ : Set X} (μ : ProbabilityMeasure Γ) (f : X →ᵇ ℝ) :
    subProbToWeakDual μ f = ∫ x : Γ, f x.1 ∂(μ : Measure Γ) := rfl

private theorem continuous_subProbToWeakDual {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Γ : Set X} (hΓ : IsCompact Γ) :
    Continuous (subProbToWeakDual (X := X) (Γ := Γ)) := by
  have : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓ
  refine WeakDual.continuous_of_continuous_eval fun f ↦ ?_
  let fΓ : Γ →ᵇ ℝ := f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction fΓ)

private theorem subProbToWeakDual_injective {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Γ : Set X} (hΓ : IsCompact Γ) :
    Function.Injective (subProbToWeakDual (X := X) (Γ := Γ)) := by
  have : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓ
  intro μ₁ μ₂ h
  let push : ProbabilityMeasure Γ → ProbabilityMeasure X :=
    fun μ ↦ ⟨(μ : Measure Γ).map Subtype.val, ⟨by
      rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩⟩
  have hpush_eq : Game.probToWeakDual (push μ₁) = Game.probToWeakDual (push μ₂) := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    have h1 : ∫ x, f x ∂(push μ₁ : Measure X) = subProbToWeakDual μ₁ f :=
      integral_map continuous_subtype_val.measurable.aemeasurable
        f.continuous.aestronglyMeasurable
    have h2 : ∫ x, f x ∂(push μ₂ : Measure X) = subProbToWeakDual μ₂ f :=
      integral_map continuous_subtype_val.measurable.aemeasurable
        f.continuous.aestronglyMeasurable
    change ∫ x, f x ∂(push μ₁ : Measure X) = ∫ x, f x ∂(push μ₂ : Measure X)
    rw [h1, h2, h]
  have hp : push μ₁ = push μ₂ := Game.probToWeakDual_injective hpush_eq
  apply Subtype.ext
  ext B hB
  have himg_meas : MeasurableSet (Subtype.val '' B : Set X) :=
    hΓ.isClosed.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hB
  have hμ := congrArg (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) (Subtype.val '' B)) hp
  change ((μ₁ : Measure Γ).map Subtype.val) (Subtype.val '' B) =
    ((μ₂ : Measure Γ).map Subtype.val) (Subtype.val '' B) at hμ
  rw [Measure.map_apply continuous_subtype_val.measurable himg_meas,
    Measure.map_apply continuous_subtype_val.measurable himg_meas,
    Set.preimage_image_eq B Subtype.val_injective] at hμ
  exact hμ

private def probDualSet {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (Γ : Set X) : Set (WeakDual ℝ (X →ᵇ ℝ)) :=
  range (subProbToWeakDual (X := X) (Γ := Γ))

private theorem probDualSet_isCompact {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Γ : Set X} (hΓ : IsCompact Γ) :
    IsCompact (probDualSet Γ) := by
  have : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓ
  simpa only [probDualSet, image_univ] using
    isCompact_univ.image (continuous_subProbToWeakDual hΓ)

private theorem probDualSet_nonempty {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Γ : Set X} (hΓ_ne : Γ.Nonempty) :
    (probDualSet Γ).Nonempty := by
  obtain ⟨x, hx⟩ := hΓ_ne
  exact ⟨subProbToWeakDual ⟨Measure.dirac ⟨x, hx⟩, Measure.dirac.isProbabilityMeasure⟩,
    ⟨⟨Measure.dirac ⟨x, hx⟩, Measure.dirac.isProbabilityMeasure⟩, rfl⟩⟩

private theorem probDualSet_convex {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {Γ : Set X} (hΓ : IsCompact Γ) :
    Convex ℝ (probDualSet Γ) := by
  have : CompactSpace Γ := isCompact_iff_compactSpace.mp hΓ
  rintro _ ⟨μ₁, rfl⟩ _ ⟨μ₂, rfl⟩ a b ha hb hab
  let ν : Measure Γ := ENNReal.ofReal a • (μ₁ : Measure Γ) + ENNReal.ofReal b • (μ₂ : Measure Γ)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  refine ⟨⟨ν, hν_prob⟩, ?_⟩
  refine ContinuousLinearMap.ext fun f ↦ ?_
  let fΓ : Γ →ᵇ ℝ := f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
  have hf_int₁ : Integrable (fun x : Γ ↦ f x.1) (μ₁ : Measure Γ) :=
    fΓ.integrable (μ := (μ₁ : Measure Γ))
  have hf_int₂ : Integrable (fun x : Γ ↦ f x.1) (μ₂ : Measure Γ) :=
    fΓ.integrable (μ := (μ₂ : Measure Γ))
  change ∫ x : Γ, f x.1 ∂(ENNReal.ofReal a • (μ₁ : Measure Γ) +
      ENNReal.ofReal b • (μ₂ : Measure Γ)) =
    a * ∫ x : Γ, f x.1 ∂(μ₁ : Measure Γ) + b * ∫ x : Γ, f x.1 ∂(μ₂ : Measure Γ)
  rw [integral_add_measure (hf_int₁.smul_measure ENNReal.ofReal_ne_top)
      (hf_int₂.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

/-- Pushforward of a finite product measure on compact subtypes along coordinatewise inclusions
equals the product of the pushed-forward measures. -/
private theorem map_pi_subtype_eq_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {Γ : ∀ i, Set (X i)}
    (μ : ∀ i, Measure (Γ i)) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).map (fun a : (∀ i, Γ i) ↦ fun i ↦ (a i).1) =
      Measure.pi (fun i ↦ (μ i).map Subtype.val) := by
  have : ∀ i, IsProbabilityMeasure ((μ i).map Subtype.val) := fun i ↦
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  symm
  refine Measure.pi_eq fun t ht ↦ ?_
  have hmeas_inc : Measurable (fun a : (∀ i, Γ i) ↦ fun i ↦ (a i).1) :=
    measurable_pi_iff.mpr fun i ↦
      measurable_subtype_coe.comp (measurable_pi_apply i)
  rw [Measure.map_apply hmeas_inc (MeasurableSet.univ_pi ht)]
  have hpre : (fun a : (∀ i, Γ i) ↦ fun i ↦ (a i).1) ⁻¹' Set.univ.pi t =
      Set.univ.pi (fun i ↦ (Subtype.val : Γ i → X i) ⁻¹' t i) := by
    ext a; simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply measurable_subtype_coe (ht i)]

private noncomputable def finkB (i : ι) : ℝ :=
  (G.playerMDP i).costBound / (1 - (G.discount i : ℝ))

private theorem finkB_nonneg (i : ι) : 0 ≤ finkB G i :=
  div_nonneg (G.playerMDP i).costBound_nonneg
    (sub_pos.mpr (show (G.discount i : ℝ) < 1 from G.discount_lt_one i)).le

private abbrev finkE (ι S : Type*) (A : ι → Type*) [∀ _i, TopologicalSpace (A _i)] :=
  (∀ i : ι, S → WeakDual ℝ (A i →ᵇ ℝ)) × (∀ _ : ι, S → ℝ)

private def finkK : Set (finkE ι S A) :=
  {p | (∀ i s, p.1 i s ∈ probDualSet (G.admissible i s)) ∧
       (∀ i s, |p.2 i s| ≤ finkB G i)}

private theorem finkK_convex : Convex ℝ (finkK G) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i s ↦ probDualSet_convex (G.isCompact_admissible i s) (hp.1 i s) (hq.1 i s)
      ha hb hab, fun i s ↦ ?_⟩
  calc |a * p.2 i s + b * q.2 i s|
      ≤ |a * p.2 i s| + |b * q.2 i s| := abs_add_le _ _
    _ = a * |p.2 i s| + b * |q.2 i s| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * finkB G i + b * finkB G i := add_le_add
        (mul_le_mul_of_nonneg_left (hp.2 i s) ha)
        (mul_le_mul_of_nonneg_left (hq.2 i s) hb)
    _ = finkB G i := by rw [← add_mul, hab, one_mul]

private theorem finkK_isCompact : IsCompact (finkK G) := by
  have hK_eq : finkK G =
      (Set.univ.pi fun i ↦ Set.univ.pi fun s ↦ probDualSet (G.admissible i s)) ×ˢ
      (Set.univ.pi fun i ↦ Set.univ.pi fun _ : S ↦ Icc (-finkB G i) (finkB G i)) := by
    ext ⟨δ, v⟩
    change ((∀ i s, δ i s ∈ probDualSet (G.admissible i s)) ∧
        (∀ i s, |v i s| ≤ finkB G i)) ↔
      (∀ i ∈ Set.univ, ∀ s ∈ Set.univ, δ i s ∈ probDualSet (G.admissible i s)) ∧
      (∀ i ∈ Set.univ, ∀ s ∈ Set.univ, v i s ∈ Icc (-finkB G i) (finkB G i))
    simp only [mem_univ, forall_true_left, mem_Icc, abs_le]
  rw [hK_eq]
  exact (isCompact_univ_pi fun i ↦ isCompact_univ_pi fun s ↦
      probDualSet_isCompact (G.isCompact_admissible i s)).prod
    (isCompact_univ_pi fun i ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)

private theorem finkK_nonempty : (finkK G).Nonempty :=
  ⟨⟨fun i s ↦ (probDualSet_nonempty (G.nonempty_admissible i s)).some, fun _ _ ↦ 0⟩,
    fun i s ↦ (probDualSet_nonempty (G.nonempty_admissible i s)).some_mem,
    fun i _ ↦ by simpa only [abs_zero] using finkB_nonneg G i⟩

private noncomputable def finkDefMu (i : ι) (s : S) : ProbabilityMeasure (G.admissible i s) :=
  ⟨Measure.dirac ⟨(G.nonempty_admissible i s).some, (G.nonempty_admissible i s).some_mem⟩,
    Measure.dirac.isProbabilityMeasure⟩

/-- Inverse map from `probDualSet (G.admissible i s)` back to
`ProbabilityMeasure (G.admissible i s)`. -/
private noncomputable def finkInvSub (i : ι) (s : S) (w : WeakDual ℝ (A i →ᵇ ℝ)) :
    ProbabilityMeasure (G.admissible i s) := by
  classical
  exact if hw : w ∈ probDualSet (G.admissible i s) then hw.choose else finkDefMu G i s

private theorem finkInvSub_spec {i : ι} {s : S} {w : WeakDual ℝ (A i →ᵇ ℝ)}
    (hw : w ∈ probDualSet (G.admissible i s)) :
    subProbToWeakDual (finkInvSub G i s w) = w := by
  classical
  unfold finkInvSub
  rw [dite_eq_left hw]
  exact hw.choose_spec

private theorem finkInvSub_continuousOn (i : ι) (s : S) :
    ContinuousOn (finkInvSub G i s) (probDualSet (G.admissible i s)) := by
  have : CompactSpace (G.admissible i s) :=
    isCompact_iff_compactSpace.mp (G.isCompact_admissible i s)
  let e := subProbToWeakDual (X := A i) (Γ := G.admissible i s)
  have hcont : Continuous e := continuous_subProbToWeakDual (G.isCompact_admissible i s)
  have hinj : Function.Injective e := subProbToWeakDual_injective (G.isCompact_admissible i s)
  have hclosed : IsClosedMap e := hcont.isClosedMap
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨e '' C, hclosed C hC, ?_⟩
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hmem, hw⟩
    exact ⟨⟨finkInvSub G i s w, hmem, finkInvSub_spec G hw⟩, hw⟩
  · rintro ⟨⟨μ, hμC, hμw⟩, hw⟩
    refine ⟨?_, hw⟩
    have heq : finkInvSub G i s w = μ := hinj (by
      change subProbToWeakDual (finkInvSub G i s w) = subProbToWeakDual μ
      rw [finkInvSub_spec G hw]
      exact hμw.symm)
    rwa [heq]

private noncomputable def finkPushM (i : ι) (s : S)
    (μ : ProbabilityMeasure (G.admissible i s)) : Measure (A i) :=
  (μ : Measure (G.admissible i s)).map Subtype.val

private theorem finkPushM_isProb (i : ι) (s : S)
    (μ : ProbabilityMeasure (G.admissible i s)) :
    IsProbabilityMeasure (finkPushM G i s μ) :=
  ⟨by rw [finkPushM, Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private theorem finkPushM_adm (i : ι) (s : S)
    (μ : ProbabilityMeasure (G.admissible i s)) :
    finkPushM G i s μ (G.admissible i s) = 1 := by
  have hcl := (G.isCompact_admissible i s).isClosed.measurableSet
  rw [finkPushM, Measure.map_apply continuous_subtype_val.measurable hcl]
  have hpre : (Subtype.val : G.admissible i s → A i) ⁻¹' G.admissible i s = Set.univ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
  rw [hpre, measure_univ]

private noncomputable def finkToBM [Countable S] [MeasurableSingletonClass S]
    (i : ι) (v : S → ℝ) (hv : ∀ s, |v s| ≤ finkB G i) : BoundedMeasurable S :=
  ⟨v, measurable_of_countable v, ⟨finkB G i, hv⟩⟩

private noncomputable def finkToBMTotal [Countable S] [MeasurableSingletonClass S]
    (i : ι) (v : S → ℝ) : BoundedMeasurable S := by
  classical
  exact if hv : ∀ s, |v s| ≤ finkB G i then finkToBM G i v hv else 0

private theorem finkToBMTotal_eq [Countable S] [MeasurableSingletonClass S]
    (i : ι) (v : S → ℝ) (hv : ∀ s, |v s| ≤ finkB G i) :
    finkToBMTotal G i v = finkToBM G i v hv := by
  classical
  unfold finkToBMTotal
  exact dite_eq_left hv

private noncomputable def finkQfn [Countable S] [MeasurableSingletonClass S]
    (i : ι) (v : ∀ _ : ι, S → ℝ) (s : S) (a : ∀ j, G.admissible j s) : ℝ :=
  (G.playerMDP i).actionValue (finkToBMTotal G i (v i)) s (fun j ↦ (a j).1)

private theorem finkQfn_continuous [Countable S] [MeasurableSingletonClass S]
    (i : ι) (v : ∀ _ : ι, S → ℝ) (s : S) : Continuous (finkQfn G i v s) := by
  have hsub : Continuous (fun a : (∀ j, G.admissible j s) ↦ (fun j ↦ (a j).1 : ∀ j, A j)) :=
    continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j)
  exact (G.stagePayoffCont i (finkToBMTotal G i (v i)) s).continuous.comp hsub

private noncomputable def finkJointMu (i : ι) (p : finkE ι S A) (s : S)
    (d : WeakDual ℝ (A i →ᵇ ℝ)) (j : ι) : ProbabilityMeasure (G.admissible j s) :=
  if hj : j = i then finkInvSub G j s (hj ▸ d) else finkInvSub G j s (p.1 j s)

private noncomputable def finkEqVal [Countable S] [MeasurableSingletonClass S]
    (i : ι) (p : finkE ι S A) (s : S) (d : WeakDual ℝ (A i →ᵇ ℝ)) : ℝ :=
  ∫ a : (∀ j, G.admissible j s), finkQfn G i p.2 s a
    ∂(Measure.pi fun j ↦ (finkJointMu G i p s d j : Measure _))

private theorem finkEqVal_continuousOn [Countable S] [MeasurableSingletonClass S]
    (htight : ∀ s : S, ∀ ε : ℝ, 0 < ε →
      ∃ F : Finset S, ∀ a : ∀ i, A i,
        ((G.transition (s, a)) (F : Set S)ᶜ).toReal < ε)
    (i : ι) (s : S) :
    ContinuousOn (fun q : finkE ι S A × WeakDual ℝ (A i →ᵇ ℝ) ↦ finkEqVal G i q.1 s q.2)
      (finkK G ×ˢ probDualSet (G.admissible i s)) := by
  have : ∀ j, CompactSpace (G.admissible j s) :=
    fun j ↦ isCompact_iff_compactSpace.mp (G.isCompact_admissible j s)
  intro q₀ hq₀
  change Tendsto _ _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hterm1 : ContinuousOn
      (fun q : finkE ι S A × WeakDual ℝ (A i →ᵇ ℝ) ↦
        ∫ a : (∀ j, G.admissible j s), finkQfn G i q₀.1.2 s a
          ∂(Measure.pi fun j ↦ (finkJointMu G i q.1 s q.2 j : Measure _)))
      (finkK G ×ˢ probDualSet (G.admissible i s)) := by
    have hmap_cont : ContinuousOn
        (fun q : finkE ι S A × WeakDual ℝ (A i →ᵇ ℝ) ↦
          fun j : ι ↦ finkJointMu G i q.1 s q.2 j)
        (finkK G ×ˢ probDualSet (G.admissible i s)) := by
      refine continuousOn_pi.mpr fun j ↦ ?_
      by_cases hj : j = i
      · subst hj
        have heq : (fun q : finkE ι S A × WeakDual ℝ (A j →ᵇ ℝ) ↦
            finkJointMu G j q.1 s q.2 j) = fun q ↦ finkInvSub G j s q.2 := by
          funext q; simp [finkJointMu]
        rw [heq]
        exact (finkInvSub_continuousOn G j s).comp continuousOn_snd fun q hq ↦ hq.2
      · have heq : (fun q : finkE ι S A × WeakDual ℝ (A i →ᵇ ℝ) ↦
            finkJointMu G i q.1 s q.2 j) = fun q ↦ finkInvSub G j s (q.1.1 j s) := by
          funext q; simp [finkJointMu, hj]
        rw [heq]
        have hproj : Continuous (fun q : finkE ι S A × WeakDual ℝ (A i →ᵇ ℝ) ↦ q.1.1 j s) :=
          (continuous_apply s).comp ((continuous_apply j).comp
            (continuous_fst.comp continuous_fst))
        exact (finkInvSub_continuousOn G j s).comp hproj.continuousOn (fun q hq ↦ hq.1.1 j s)
    exact (Game.continuous_integral_pi_probabilityMeasure
      ⟨finkQfn G i q₀.1.2 s, finkQfn_continuous G i q₀.1.2 s⟩).comp_continuousOn hmap_cont
  have hterm1_mem : {q : finkE ι S A × WeakDual ℝ (A i →ᵇ ℝ) |
      |(∫ a : (∀ j, G.admissible j s), finkQfn G i q₀.1.2 s a
          ∂(Measure.pi fun j ↦ (finkJointMu G i q.1 s q.2 j : Measure _))) -
        finkEqVal G i q₀.1 s q₀.2| < ε / 2} ∈
      𝓝[finkK G ×ˢ probDualSet (G.admissible i s)] q₀ := by
    have h := (hterm1 q₀ hq₀) (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 2))
    filter_upwards [h] with q hq
    simpa only [Real.dist_eq, mem_preimage, Metric.mem_ball, mem_ofPred_eq, finkEqVal] using hq
  have hB_nn := finkB_nonneg G i
  have htail_pos : 0 < ε / (8 * (finkB G i + 1)) := by positivity
  obtain ⟨F, hF⟩ := htight s (ε / (8 * (finkB G i + 1))) htail_pos
  have hF_mem : {q : finkE ι S A × WeakDual ℝ (A i →ᵇ ℝ) |
      ∀ s' ∈ F, |q.1.2 i s' - q₀.1.2 i s'| < ε / 4} ∈
      𝓝[finkK G ×ˢ probDualSet (G.admissible i s)] q₀ := by
    have hopen : IsOpen {q : finkE ι S A × WeakDual ℝ (A i →ᵇ ℝ) |
        ∀ s' ∈ F, |q.1.2 i s' - q₀.1.2 i s'| < ε / 4} := by
      have hset : {q : finkE ι S A × WeakDual ℝ (A i →ᵇ ℝ) |
          ∀ s' ∈ F, |q.1.2 i s' - q₀.1.2 i s'| < ε / 4} =
        ⋂ s' ∈ F, {q : finkE ι S A × WeakDual ℝ (A i →ᵇ ℝ) |
          |q.1.2 i s' - q₀.1.2 i s'| < ε / 4} := by
        ext q; simp
      rw [hset]
      refine isOpen_biInter_finset fun s' _ ↦ isOpen_lt ?_ continuous_const
      have hp : Continuous (fun q : finkE ι S A × WeakDual ℝ (A i →ᵇ ℝ) ↦ q.1.2 i s') :=
        (continuous_apply s').comp ((continuous_apply i).comp
          (continuous_snd.comp continuous_fst))
      exact (hp.sub continuous_const).abs
    exact mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds fun s' _ ↦ by
      simp only [sub_self, abs_zero]; linarith)
  filter_upwards [hterm1_mem, hF_mem, self_mem_nhdsWithin] with q hq1 hqF hqK
  rw [Real.dist_eq]
  have hdiff_Q : ∀ a : (∀ j, G.admissible j s),
      |finkQfn G i q.1.2 s a - finkQfn G i q₀.1.2 s a| ≤ ε / 2 := by
    intro a
    let v₁ := finkToBMTotal G i (q.1.2 i)
    let v₀ := finkToBMTotal G i (q₀.1.2 i)
    have hv₁_eq : ∀ s', v₁ s' = q.1.2 i s' := fun s' ↦ by
      change finkToBMTotal G i (q.1.2 i) s' = q.1.2 i s'
      rw [finkToBMTotal_eq G i _ (hqK.1.2 i)]; rfl
    have hv₀_eq : ∀ s', v₀ s' = q₀.1.2 i s' := fun s' ↦ by
      change finkToBMTotal G i (q₀.1.2 i) s' = q₀.1.2 i s'
      rw [finkToBMTotal_eq G i _ (hq₀.1.2 i)]; rfl
    let a' : ∀ j, A j := fun j ↦ (a j).1
    have hsub : finkQfn G i q.1.2 s a - finkQfn G i q₀.1.2 s a =
        (G.discount i : ℝ) * ∫ s', (v₁ s' - v₀ s') ∂G.transition (s, a') := by
      dsimp only [finkQfn, GeneralMDP.actionValue, GeneralMarkovGame.playerMDP]
      rw [integral_sub (v₁.integrable _) (v₀.integrable _)]
      ring
    rw [hsub, abs_mul, abs_of_nonneg (G.discount i).coe_nonneg]
    have hsplit : |∫ s', (v₁ s' - v₀ s') ∂G.transition (s, a')| ≤
        ∫ s', |v₁ s' - v₀ s'| ∂G.transition (s, a') :=
      abs_integral_le_integral_abs
    have hint_bound : ∫ s', |v₁ s' - v₀ s'| ∂G.transition (s, a') ≤ ε / 2 := by
      let g₁ : S → ℝ := (F : Set S).indicator (fun s' ↦ |v₁ s' - v₀ s'|)
      let g₂ : S → ℝ := (F : Set S)ᶜ.indicator (fun s' ↦ |v₁ s' - v₀ s'|)
      have hdecomp : (fun s' ↦ |v₁ s' - v₀ s'|) = fun s' ↦ g₁ s' + g₂ s' := by
        funext s'; by_cases hm : s' ∈ (F : Set S) <;> simp [g₁, g₂, hm]
      have hi₁ : Integrable g₁ (G.transition (s, a')) :=
        ((v₁ - v₀).integrable _).norm.indicator F.measurableSet
      have hi₂ : Integrable g₂ (G.transition (s, a')) :=
        ((v₁ - v₀).integrable _).norm.indicator F.measurableSet.compl
      rw [hdecomp, integral_add hi₁ hi₂]
      have hI1 : ∫ s', g₁ s' ∂G.transition (s, a') ≤ ε / 4 := by
        calc ∫ s', g₁ s' ∂G.transition (s, a')
            ≤ ∫ _, (ε / 4) ∂G.transition (s, a') := by
                refine integral_mono hi₁ (integrable_const _) fun s' ↦ ?_
                by_cases hm : s' ∈ (F : Set S)
                · simp only [g₁, Set.indicator_of_mem hm, hv₁_eq, hv₀_eq]
                  exact (hqF s' hm).le
                · simp only [g₁, Set.indicator_of_notMem hm]; linarith
          _ = ε / 4 := by simp
      have hI2 : ∫ s', g₂ s' ∂G.transition (s, a') ≤ ε / 4 := by
        calc ∫ s', g₂ s' ∂G.transition (s, a')
            ≤ ∫ s', (F : Set S)ᶜ.indicator (fun _ ↦ 2 * (finkB G i + 1)) s'
                ∂G.transition (s, a') := by
                refine integral_mono hi₂
                  ((integrable_const _).indicator F.measurableSet.compl) fun s' ↦ ?_
                by_cases hm : s' ∈ (F : Set S)ᶜ
                · simp only [g₂, Set.indicator_of_mem hm, hv₁_eq, hv₀_eq]
                  calc |q.1.2 i s' - q₀.1.2 i s'|
                      ≤ |q.1.2 i s'| + |q₀.1.2 i s'| := abs_sub _ _
                    _ ≤ finkB G i + finkB G i := add_le_add (hqK.1.2 i s') (hq₀.1.2 i s')
                    _ ≤ 2 * (finkB G i + 1) := by linarith
                · simp [g₂, hm]
          _ = (2 * (finkB G i + 1)) * ((G.transition (s, a')) (F : Set S)ᶜ).toReal := by
                rw [integral_indicator F.measurableSet.compl, setIntegral_const,
                  smul_eq_mul, mul_comm, Measure.real]
          _ ≤ (2 * (finkB G i + 1)) * (ε / (8 * (finkB G i + 1))) :=
                mul_le_mul_of_nonneg_left (hF a').le (by positivity)
          _ = ε / 4 := by
                have hpos : (finkB G i + 1 : ℝ) ≠ 0 := by linarith
                field_simp [hpos]; ring
      linarith
    calc (G.discount i : ℝ) * |∫ s', (v₁ s' - v₀ s') ∂G.transition (s, a')|
        ≤ 1 * (ε / 2) := mul_le_mul (G.discount_lt_one i).le
            (hsplit.trans hint_bound) (abs_nonneg _) zero_le_one
      _ = ε / 2 := one_mul _
  let ν : Measure (∀ j, G.admissible j s) :=
    Measure.pi fun j ↦ (finkJointMu G i q.1 s q.2 j : Measure _)
  let mid : ℝ := ∫ a : (∀ j, G.admissible j s), finkQfn G i q₀.1.2 s a ∂ν
  have hterm2 : |finkEqVal G i q.1 s q.2 - mid| ≤ ε / 2 := by
    have h1i : Integrable (finkQfn G i q.1.2 s) ν :=
      (finkQfn_continuous G i q.1.2 s).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2i : Integrable (finkQfn G i q₀.1.2 s) ν :=
      (finkQfn_continuous G i q₀.1.2 s).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change |∫ a, finkQfn G i q.1.2 s a ∂ν - ∫ a, finkQfn G i q₀.1.2 s a ∂ν| ≤ ε / 2
    rw [← integral_sub h1i h2i]
    calc |∫ a, (finkQfn G i q.1.2 s a - finkQfn G i q₀.1.2 s a) ∂ν|
        ≤ ∫ a, |finkQfn G i q.1.2 s a - finkQfn G i q₀.1.2 s a| ∂ν :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, (ε / 2) ∂ν := integral_mono (h1i.sub h2i).norm (integrable_const _) hdiff_Q
      _ = ε / 2 := by simp
  have htri := abs_add_le (finkEqVal G i q.1 s q.2 - mid) (mid - finkEqVal G i q₀.1 s q₀.2)
  rw [sub_add_sub_cancel] at htri
  have hq1' : |mid - finkEqVal G i q₀.1 s q₀.2| < ε / 2 := hq1
  linarith

private noncomputable def finkMinVal [Countable S] [MeasurableSingletonClass S]
    (i : ι) (p : finkE ι S A) (s : S) : ℝ :=
  ⨅ d : probDualSet (G.admissible i s), finkEqVal G i p s d.1

private theorem finkEqVal_abs_le [Countable S] [MeasurableSingletonClass S]
    (i : ι) (p : finkE ι S A) (s : S) (d : WeakDual ℝ (A i →ᵇ ℝ)) :
    |finkEqVal G i p s d| ≤
      (G.playerMDP i).costBound + (G.discount i : ℝ) * ‖finkToBMTotal G i (p.2 i)‖ := by
  have : ∀ j, CompactSpace (G.admissible j s) :=
    fun j ↦ isCompact_iff_compactSpace.mp (G.isCompact_admissible j s)
  let ν : Measure (∀ j, G.admissible j s) :=
    Measure.pi fun j ↦ (finkJointMu G i p s d j : Measure _)
  have hqi : Integrable (finkQfn G i p.2 s) ν :=
    (finkQfn_continuous G i p.2 s).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc |finkEqVal G i p s d|
      ≤ ∫ a, |finkQfn G i p.2 s a| ∂ν := by
        dsimp only [finkEqVal]; exact abs_integral_le_integral_abs
    _ ≤ ∫ _, ((G.playerMDP i).costBound +
          (G.discount i : ℝ) * ‖finkToBMTotal G i (p.2 i)‖) ∂ν :=
        integral_mono hqi.norm (integrable_const _) fun a ↦
          (G.playerMDP i).abs_actionValue_le (finkToBMTotal G i (p.2 i)) s (fun j ↦ (a j).1)
    _ = (G.playerMDP i).costBound + (G.discount i : ℝ) * ‖finkToBMTotal G i (p.2 i)‖ := by simp

private theorem finkMinVal_bddBelow [Countable S] [MeasurableSingletonClass S]
    (i : ι) (p : finkE ι S A) (s : S) :
    BddBelow (range fun d : probDualSet (G.admissible i s) ↦ finkEqVal G i p s d.1) := by
  refine ⟨-((G.playerMDP i).costBound +
    (G.discount i : ℝ) * ‖finkToBMTotal G i (p.2 i)‖), ?_⟩
  rintro _ ⟨d, rfl⟩
  linarith [(abs_le.mp (finkEqVal_abs_le G i p s d.1)).1]

private theorem finkMinVal_attained [Countable S] [MeasurableSingletonClass S]
    (htight : ∀ s : S, ∀ ε : ℝ, 0 < ε →
      ∃ F : Finset S, ∀ a : ∀ i, A i,
        ((G.transition (s, a)) (F : Set S)ᶜ).toReal < ε)
    (i : ι) (p : finkE ι S A) (hp : p ∈ finkK G) (s : S) :
    ∃ d ∈ probDualSet (G.admissible i s), finkEqVal G i p s d = finkMinVal G i p s := by
  have hcont_d : ContinuousOn (fun d ↦ finkEqVal G i p s d) (probDualSet (G.admissible i s)) :=
    (finkEqVal_continuousOn G htight i s).comp
      (continuousOn_const.prodMk continuousOn_id) fun d hd ↦ ⟨hp, hd⟩
  obtain ⟨d, hd, hmin⟩ := (probDualSet_isCompact (G.isCompact_admissible i s)).exists_isMinOn
    (probDualSet_nonempty (G.nonempty_admissible i s)) hcont_d
  have : Nonempty (probDualSet (G.admissible i s)) :=
    (probDualSet_nonempty (G.nonempty_admissible i s)).to_subtype
  refine ⟨d, hd, le_antisymm ?_ (ciInf_le (finkMinVal_bddBelow G i p s) ⟨d, hd⟩)⟩
  exact le_ciInf fun d' ↦ hmin d'.2

private theorem finkMinVal_bound [Countable S] [MeasurableSingletonClass S]
    (htight : ∀ s : S, ∀ ε : ℝ, 0 < ε →
      ∃ F : Finset S, ∀ a : ∀ i, A i,
        ((G.transition (s, a)) (F : Set S)ᶜ).toReal < ε)
    (i : ι) (p : finkE ι S A) (hp : p ∈ finkK G) (s : S) :
    |finkMinVal G i p s| ≤ finkB G i := by
  obtain ⟨d, _, heq⟩ := finkMinVal_attained G htight i p hp s
  rw [← heq]
  have hnorm_v : ‖finkToBMTotal G i (p.2 i)‖ ≤ finkB G i := by
    rw [finkToBMTotal_eq G i _ (hp.2 i)]
    exact (BoundedMeasurable.norm_le_iff (finkB_nonneg G i)).mpr (hp.2 i)
  calc |finkEqVal G i p s d|
      ≤ (G.playerMDP i).costBound + (G.discount i : ℝ) * ‖finkToBMTotal G i (p.2 i)‖ :=
        finkEqVal_abs_le G i p s d
    _ ≤ (G.playerMDP i).costBound + (G.discount i : ℝ) * finkB G i :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm_v (G.discount i).coe_nonneg)
    _ = finkB G i := by
        dsimp only [finkB]
        have hpos : 1 - (G.discount i : ℝ) ≠ 0 :=
          (sub_pos.mpr (show (G.discount i : ℝ) < 1 from G.discount_lt_one i)).ne'
        field_simp [hpos]; ring

private theorem finkMinVal_continuousOn [Countable S] [MeasurableSingletonClass S]
    (htight : ∀ s : S, ∀ ε : ℝ, 0 < ε →
      ∃ F : Finset S, ∀ a : ∀ i, A i,
        ((G.transition (s, a)) (F : Set S)ᶜ).toReal < ε)
    (i : ι) (s : S) :
    ContinuousOn (fun p : finkE ι S A ↦ finkMinVal G i p s) (finkK G) := by
  intro p₀ hp₀
  change Tendsto _ _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hU : ∀ d ∈ probDualSet (G.admissible i s),
      ∃ WO : Set (finkE ι S A) × Set (WeakDual ℝ (A i →ᵇ ℝ)),
        IsOpen WO.1 ∧ IsOpen WO.2 ∧ p₀ ∈ WO.1 ∧ d ∈ WO.2 ∧
        ∀ p ∈ finkK G ∩ WO.1, ∀ d' ∈ probDualSet (G.admissible i s) ∩ WO.2,
          |finkEqVal G i p s d' - finkEqVal G i p₀ s d'| < ε := by
    intro d hd
    have hcw := (finkEqVal_continuousOn G htight i s) (p₀, d) ⟨hp₀, hd⟩
    obtain ⟨U, hU_mem, hU_ball⟩ := Filter.eventually_iff_exists_mem.mp
      (Metric.tendsto_nhds.mp hcw (ε / 2) (half_pos hε))
    rw [nhdsWithin_prod_eq, mem_prod_iff] at hU_mem
    obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := hU_mem
    rw [mem_nhdsWithin] at hU₁ hU₂
    obtain ⟨W₁, hW₁o, hpW₁, hW₁s⟩ := hU₁
    obtain ⟨W₂, hW₂o, hdW₂, hW₂s⟩ := hU₂
    refine ⟨(W₁, W₂), hW₁o, hW₂o, hpW₁, hdW₂, fun p hp d' hd' ↦ ?_⟩
    have h1 := hU_ball (p, d') (hsub ⟨hW₁s ⟨hp.2, hp.1⟩, hW₂s ⟨hd'.2, hd'.1⟩⟩)
    have h2 := hU_ball (p₀, d') (hsub ⟨hW₁s ⟨hpW₁, hp₀⟩, hW₂s ⟨hd'.2, hd'.1⟩⟩)
    rw [Real.dist_eq] at h1 h2
    have htri := abs_sub_le (finkEqVal G i p s d') (finkEqVal G i p₀ s d) (finkEqVal G i p₀ s d')
    rw [abs_sub_comm (finkEqVal G i p₀ s d)] at htri
    linarith
  classical
  let pick (d : WeakDual ℝ (A i →ᵇ ℝ)) : Set (finkE ι S A) × Set (WeakDual ℝ (A i →ᵇ ℝ)) :=
    if hd : d ∈ probDualSet (G.admissible i s) then (hU d hd).choose else (univ, univ)
  have hps {d : WeakDual ℝ (A i →ᵇ ℝ)} (hd : d ∈ probDualSet (G.admissible i s)) :
      IsOpen (pick d).1 ∧ IsOpen (pick d).2 ∧ p₀ ∈ (pick d).1 ∧ d ∈ (pick d).2 ∧
      ∀ p ∈ finkK G ∩ (pick d).1, ∀ d' ∈ probDualSet (G.admissible i s) ∩ (pick d).2,
        |finkEqVal G i p s d' - finkEqVal G i p₀ s d'| < ε := by
    have := (hU d hd).choose_spec
    simpa [pick, hd] using this
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    (probDualSet_isCompact (G.isCompact_admissible i s)).elim_finite_subcover_image
      (b := probDualSet (G.admissible i s)) (c := fun d ↦ (pick d).2)
      (fun d hd ↦ (hps hd).2.1)
      (fun d hd ↦ mem_iUnion₂.mpr ⟨d, hd, (hps hd).2.2.2.1⟩)
  let W : Set (finkE ι S A) := ⋂ d ∈ ht_fin.toFinset, (pick d).1
  have hWo : IsOpen W := isOpen_biInter_finset fun d hd ↦
    (hps (ht_sub (ht_fin.mem_toFinset.mp hd))).1
  have hpW : p₀ ∈ W := mem_iInter₂.mpr fun d hd ↦
    (hps (ht_sub (ht_fin.mem_toFinset.mp hd))).2.2.1
  refine Filter.mem_of_superset (inter_mem_nhdsWithin (finkK G) (hWo.mem_nhds hpW)) ?_
  rintro p ⟨hpK, hpWp⟩
  change |finkMinVal G i p s - finkMinVal G i p₀ s| < ε
  have hpt (d' : WeakDual ℝ (A i →ᵇ ℝ)) (hd' : d' ∈ probDualSet (G.admissible i s)) :
      |finkEqVal G i p s d' - finkEqVal G i p₀ s d'| < ε := by
    obtain ⟨d, hdt, hd'O⟩ := mem_iUnion₂.mp (ht_cov hd')
    exact (hps (ht_sub hdt)).2.2.2.2 p
      ⟨hpK, mem_iInter₂.mp hpWp d (ht_fin.mem_toFinset.mpr hdt)⟩ d' ⟨hd', hd'O⟩
  obtain ⟨d₁, hd₁, hmin₁⟩ := finkMinVal_attained G htight i p hpK s
  obtain ⟨d₀, hd₀, hmin₀⟩ := finkMinVal_attained G htight i p₀ hp₀ s
  have hup : finkMinVal G i p s - finkMinVal G i p₀ s < ε := by
    have h1 : finkMinVal G i p s ≤ finkEqVal G i p s d₀ :=
      ciInf_le (finkMinVal_bddBelow G i p s) ⟨d₀, hd₀⟩
    linarith [hmin₀, (abs_lt.mp (hpt d₀ hd₀)).2]
  have hlo : finkMinVal G i p₀ s - finkMinVal G i p s < ε := by
    have h2 : finkMinVal G i p₀ s ≤ finkEqVal G i p₀ s d₁ :=
      ciInf_le (finkMinVal_bddBelow G i p₀ s) ⟨d₁, hd₁⟩
    linarith [hmin₁, (abs_lt.mp (hpt d₁ hd₁)).1]
  exact abs_lt.mpr ⟨by linarith, hup⟩

private def finkBR [Countable S] [MeasurableSingletonClass S]
    (p : finkE ι S A) : Set (finkE ι S A) :=
  {q ∈ finkK G |
    ∀ i s, q.2 i s = finkMinVal G i p s ∧ finkEqVal G i p s (q.1 i s) = q.2 i s}

private theorem finkBR_convex [Countable S] [MeasurableSingletonClass S]
    (p : finkE ι S A) (_hp : p ∈ finkK G) : Convex ℝ (finkBR G p) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨finkK_convex G hq₁.1 hq₂.1 ha hb hab, fun i s ↦ ?_⟩
  have : CompactSpace (G.admissible i s) :=
    isCompact_iff_compactSpace.mp (G.isCompact_admissible i s)
  have hv : (a • q₁ + b • q₂).2 i s = finkMinVal G i p s := by
    change a * q₁.2 i s + b * q₂.2 i s = finkMinVal G i p s
    rw [(hq₁.2 i s).1, (hq₂.2 i s).1, ← add_mul, hab, one_mul]
  refine ⟨hv, ?_⟩
  rw [hv]
  let μ₁ := finkInvSub G i s (q₁.1 i s)
  let μ₂ := finkInvSub G i s (q₂.1 i s)
  let ν : Measure (G.admissible i s) :=
    ENNReal.ofReal a • (μ₁ : Measure _) + ENNReal.ofReal b • (μ₂ : Measure _)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have hinv_mix : finkInvSub G i s (a • q₁.1 i s + b • q₂.1 i s) = ⟨ν, hν_prob⟩ := by
    apply subProbToWeakDual_injective (G.isCompact_admissible i s)
    rw [finkInvSub_spec G (probDualSet_convex (G.isCompact_admissible i s)
      (hq₁.1.1 i s) (hq₂.1.1 i s) ha hb hab)]
    refine ContinuousLinearMap.ext fun f ↦ ?_
    change a * q₁.1 i s f + b * q₂.1 i s f = ∫ x : G.admissible i s, f x.1 ∂ν
    have h1 : q₁.1 i s f = ∫ x : G.admissible i s, f x.1 ∂(μ₁ : Measure _) := by
      simpa [subProbToWeakDual_apply] using
        congrArg (fun w : WeakDual ℝ (A i →ᵇ ℝ) ↦ w f) (finkInvSub_spec G (hq₁.1.1 i s)).symm
    have h2 : q₂.1 i s f = ∫ x : G.admissible i s, f x.1 ∂(μ₂ : Measure _) := by
      simpa [subProbToWeakDual_apply] using
        congrArg (fun w : WeakDual ℝ (A i →ᵇ ℝ) ↦ w f) (finkInvSub_spec G (hq₂.1.1 i s)).symm
    have hi₁ : Integrable (fun x : G.admissible i s ↦ f x.1) (μ₁ : Measure _) :=
      (f.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi₂ : Integrable (fun x : G.admissible i s ↦ f x.1) (μ₂ : Measure _) :=
      (f.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [h1, h2, integral_add_measure (hi₁.smul_measure ENNReal.ofReal_ne_top)
        (hi₂.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
  let κ_p : StationaryProfile ι S A :=
    ⟨fun j ↦ Kernel.const S (finkPushM G j s (finkInvSub G j s (p.1 j s))),
      fun j ↦ ⟨fun _ ↦ finkPushM_isProb G j s _⟩⟩
  let v_bm : BoundedMeasurable S := finkToBMTotal G i (p.2 i)
  let Qavg (x : G.admissible i s) : ℝ := (G.bestResponseMDP κ_p i).actionValue v_bm s x.1
  have hQavg_cont : Continuous Qavg :=
    ((G.bestResponseMDP κ_p i).continuous_actionValue_right
      (G.continuous_bestResponseMDP_cost_right κ_p i)
      (G.setwiseContinuous_bestResponseMDP κ_p i) v_bm s).comp continuous_subtype_val
  have hlin_eq (d : WeakDual ℝ (A i →ᵇ ℝ)) :
      finkEqVal G i p s d = ∫ x : G.admissible i s, Qavg x ∂(finkInvSub G i s d : Measure _) := by
    let τ : Kernel S (A i) := Kernel.const S (finkPushM G i s (finkInvSub G i s d))
    have : IsMarkovKernel τ := ⟨fun _ ↦ finkPushM_isProb G i s _⟩
    have hdev := G.integral_player_action_value_deviate κ_p i τ v_bm s
    have hmeas_inc : Measurable (fun a : (∀ j, G.admissible j s) ↦ fun j ↦ (a j).1) :=
      measurable_pi_iff.mpr fun j ↦
        continuous_subtype_val.measurable.comp (measurable_pi_apply j)
    have hmap_pi : Measure.pi (Function.update (fun j ↦ κ_p.kernel j s) i (τ s)) =
        (Measure.pi fun j ↦ (finkJointMu G i p s d j : Measure (G.admissible j s))).map
          (fun a j ↦ (a j).1) := by
      symm
      rw [map_pi_subtype_eq_pi]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp [finkJointMu, τ, finkPushM]
      · simp [finkJointMu, κ_p, hj, finkPushM]
    have hlhs : finkEqVal G i p s d =
        ∫ a : ∀ j, A j, (G.playerMDP i).actionValue v_bm s a
          ∂Measure.pi (Function.update (fun j ↦ κ_p.kernel j s) i (τ s)) := by
      have haesm : AEStronglyMeasurable
          (fun a : ∀ j, A j ↦ (G.playerMDP i).actionValue v_bm s a)
          ((Measure.pi fun j ↦ (finkJointMu G i p s d j : Measure (G.admissible j s))).map
            (fun a j ↦ (a j).1)) :=
        (G.stagePayoffCont i v_bm s).continuous.aestronglyMeasurable
      rw [hmap_pi, integral_map hmeas_inc.aemeasurable haesm]
      rfl
    rw [hlhs, hdev]
    exact integral_map continuous_subtype_val.measurable.aemeasurable
      ((G.bestResponseMDP κ_p i).continuous_actionValue_right
        (G.continuous_bestResponseMDP_cost_right κ_p i)
        (G.setwiseContinuous_bestResponseMDP κ_p i) v_bm s).aestronglyMeasurable
  have hQ_int₁ : Integrable Qavg (μ₁ : Measure _) :=
    hQavg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hQ_int₂ : Integrable Qavg (μ₂ : Measure _) :=
    hQavg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change finkEqVal G i p s (a • q₁.1 i s + b • q₂.1 i s) = finkMinVal G i p s
  rw [hlin_eq, hinv_mix]
  change ∫ x, Qavg x ∂ν = finkMinVal G i p s
  rw [integral_add_measure (hQ_int₁.smul_measure ENNReal.ofReal_ne_top)
      (hQ_int₂.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul,
    ← hlin_eq (q₁.1 i s), ← hlin_eq (q₂.1 i s),
    (hq₁.2 i s).2, (hq₁.2 i s).1, (hq₂.2 i s).2, (hq₂.2 i s).1, ← add_mul, hab, one_mul]

private theorem finkBR_isClosed_graph [Countable S] [MeasurableSingletonClass S]
    (htight : ∀ s : S, ∀ ε : ℝ, 0 < ε →
      ∃ F : Finset S, ∀ a : ∀ i, A i,
        ((G.transition (s, a)) (F : Set S)ᶜ).toReal < ε) :
    IsClosed {z : finkK G × finkE ι S A | z.2 ∈ finkBR G z.1.1} := by
  have hSc : IsClosed {z : finkK G × finkE ι S A | z.2 ∈ finkK G} :=
    (finkK_isCompact G).isClosed.preimage continuous_snd
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_
  by_cases hzK : z.2 ∈ finkK G
  · simp only [mem_compl_iff, finkBR, mem_ofPred_eq, hzK, true_and, not_forall, not_and] at hz
    obtain ⟨i, s, hcond⟩ := hz
    by_cases h1 : z.2.2 i s = finkMinVal G i z.1.1 s
    · have hne : finkEqVal G i z.1.1 s (z.2.1 i s) ≠ z.2.2 i s := hcond h1
      have harg_cont : Continuous (fun w : finkK G × finkE ι S A ↦ (w.1.1, w.2.1 i s)) :=
        (continuous_subtype_val.comp continuous_fst).prodMk
          ((continuous_apply s).comp ((continuous_apply i).comp
            (continuous_fst.comp continuous_snd)))
      have hval_cont : Continuous (fun w : finkK G × finkE ι S A ↦ w.2.2 i s) :=
        (continuous_apply s).comp ((continuous_apply i).comp
          (continuous_snd.comp continuous_snd))
      have hcont_at : ContinuousWithinAt
          (fun w : finkK G × finkE ι S A ↦ finkEqVal G i w.1.1 s (w.2.1 i s) - w.2.2 i s)
          {w : finkK G × finkE ι S A | w.2 ∈ finkK G} z :=
        ((finkEqVal_continuousOn G htight i s).comp harg_cont.continuousOn
          (fun w hw ↦ ⟨w.1.2, hw.1 i s⟩)).sub hval_cont.continuousOn z hzK
      have hopen_ne : {w : finkK G × finkE ι S A |
            finkEqVal G i w.1.1 s (w.2.1 i s) - w.2.2 i s ≠ 0} ∈
          𝓝[{w : finkK G × finkE ι S A | w.2 ∈ finkK G}] z :=
        hcont_at (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne))
      rw [mem_nhdsWithin] at hopen_ne
      obtain ⟨U, hUo, hzU, hUs⟩ := hopen_ne
      refine Filter.mem_of_superset (hUo.mem_nhds hzU) fun w hwU hwBR ↦ ?_
      exact hUs ⟨hwU, hwBR.1⟩ (sub_eq_zero.mpr (hwBR.2 i s).2)
    · have hval_cont : Continuous (fun w : finkK G × finkE ι S A ↦ w.2.2 i s) :=
        (continuous_apply s).comp ((continuous_apply i).comp
          (continuous_snd.comp continuous_snd))
      have hmin_cont : Continuous (fun w : finkK G × finkE ι S A ↦ finkMinVal G i w.1.1 s) :=
        (finkMinVal_continuousOn G htight i s).comp_continuous
          (continuous_subtype_val.comp continuous_fst) fun w ↦ w.1.2
      refine Filter.mem_of_superset
        ((isOpen_ne.preimage (hval_cont.sub hmin_cont)).mem_nhds (sub_ne_zero.mpr h1))
        fun w hw hwBR ↦ hw (sub_eq_zero.mpr (hwBR.2 i s).1)
  · exact Filter.mem_of_superset (hSc.isOpen_compl.mem_nhds hzK) fun w hw hwBR ↦ hw hwBR.1

/-- **Fink–Takahashi stationary Markov perfect equilibrium existence (`17.15`).**
On a countable (including finite) discrete state space `S`, finite player set `ι`, state-dependent
compact metric Borel continuous action spaces `A i`, and player-specific discounts `discount i < 1`,
suppose the transition kernel family `{G.transition (s, a) | a ∈ ∏_i A i}` is tight at every state
`s` (i.e., `∀ s, ∀ ε > 0, ∃ F : Finset S, ∀ a, G.transition (s, a) Fᶜ < ε`). Then `G` admits an
admissible stationary Markov perfect equilibrium `κ*` against all admissible full-history randomized
behavioral unilateral deviations for every initial probability measure `μ₀`.
Proved directly via `fan_glicksberg_fixedPoint` on the joint weak-* strategy / pointwise value
product space `(∀ i, S → WeakDual ℝ (A i →ᵇ ℝ)) × (∀ i, S → ℝ)`.
Adapted from [fink1964] (differs from the finite-state statement by allowing countably infinite
discrete state spaces with tight transition kernels and player-specific discounts). -/
@[main_result, cite fink1964 "Equilibrium in a stochastic n-person game" (relation := adapted)]
theorem fink_takahashi_mpe_exists
    [Countable S] [MeasurableSingletonClass S]
    (htight : ∀ s : S, ∀ ε : ℝ, 0 < ε →
      ∃ F : Finset S, ∀ a : ∀ i, A i,
        ((G.transition (s, a)) (F : Set S)ᶜ).toReal < ε) :
    ∃ (κ : StationaryProfile ι S A),
      (∀ i s, κ.kernel i s (G.admissible i s) = 1) ∧
      (∀ (i : ι) (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
        (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := ∀ j, A j) n × S) (A i))
        [∀ n, IsMarkovKernel (τ_cont n)],
        (∀ s, τ_init s (G.admissible i s) = 1) →
        (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
        ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
          G.playerReturn (stationaryHistoryProfile κ) i μ₀ ≤
            G.playerReturn
              (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀) := by
  have hBR_maps : ∀ p ∈ finkK G, finkBR G p ⊆ finkK G := fun _ _ _ hq ↦ hq.1
  have hBR_ne : ∀ p ∈ finkK G, (finkBR G p).Nonempty := by
    intro p hp
    choose δ' hδ'_mem hδ'_eq using fun i s ↦ finkMinVal_attained G htight i p hp s
    exact ⟨(δ', fun i s ↦ finkMinVal G i p s),
      ⟨hδ'_mem, fun i s ↦ finkMinVal_bound G htight i p hp s⟩,
      fun i s ↦ ⟨rfl, hδ'_eq i s⟩⟩
  let _ : ∀ i, LocallyConvexSpace ℝ (WeakDual ℝ (A i →ᵇ ℝ)) := fun i ↦
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ (A i →ᵇ ℝ))))
  obtain ⟨pstar, hpstar_K, hpstar_fix⟩ :=
    fan_glicksberg_fixedPoint (finkK_convex G) (finkK_isCompact G) (finkK_nonempty G)
      (finkBR_isClosed_graph G htight) hBR_maps (finkBR_convex G) hBR_ne
  let κstar : StationaryProfile ι S A :=
    ⟨fun i ↦ ⟨fun s ↦ finkPushM G i s (finkInvSub G i s (pstar.1 i s)), measurable_of_countable _⟩,
      fun i ↦ ⟨fun s ↦ finkPushM_isProb G i s _⟩⟩
  have hκ_adm : ∀ i s, κstar.kernel i s (G.admissible i s) = 1 :=
    fun i s ↦ finkPushM_adm G i s _
  let vstar (i : ι) : BoundedMeasurable S := finkToBM G i (pstar.2 i) (hpstar_K.2 i)
  have hv_eq_bm (i : ι) : finkToBMTotal G i (pstar.2 i) = vstar i :=
    finkToBMTotal_eq G i (pstar.2 i) (hpstar_K.2 i)
  have hmeas_inc (s : S) : Measurable (fun a : (∀ j, G.admissible j s) ↦ fun j ↦ (a j).1) :=
    measurable_pi_iff.mpr fun j ↦
      continuous_subtype_val.measurable.comp (measurable_pi_apply j)
  have hκ_eval (i : ι) : G.playerEvalOperator κstar i (vstar i) = vstar i := by
    ext s
    have hfix := (hpstar_fix.2 i s).2
    have hlhs : G.playerEvalOperator κstar i (vstar i) s = finkEqVal G i pstar s (pstar.1 i s) := by
      dsimp only [GeneralMarkovGame.playerEvalOperator, finkEqVal, finkQfn]
      rw [hv_eq_bm i]
      have hmap_pi : jointStationaryKernel κstar s =
          (Measure.pi fun j ↦ (finkInvSub G j s (pstar.1 j s) : Measure (G.admissible j s))).map
            (fun a j ↦ (a j).1) := by
        symm
        rw [map_pi_subtype_eq_pi]
        rfl
      change ∫ a, (G.playerMDP i).actionValue (vstar i) s a ∂jointStationaryKernel κstar s = _
      have haesm : AEStronglyMeasurable
          (fun a : ∀ j, A j ↦ (G.playerMDP i).actionValue (vstar i) s a)
          ((Measure.pi fun j ↦ (finkInvSub G j s (pstar.1 j s) : Measure (G.admissible j s))).map
            (fun a j ↦ (a j).1)) :=
        (G.stagePayoffCont i (vstar i) s).continuous.aestronglyMeasurable
      rw [hmap_pi, integral_map (hmeas_inc s).aemeasurable haesm]
      have hmu_eq : ∀ j : ι,
          (finkJointMu G i pstar s (pstar.1 i s) j : Measure (G.admissible j s)) =
            (finkInvSub G j s (pstar.1 j s) : Measure (G.admissible j s)) := by
        intro j; by_cases hj : j = i
        · subst hj; simp [finkJointMu]
        · simp [finkJointMu, hj]
      simp_rw [hmu_eq]
    rw [hlhs, hfix]
    rfl
  have hκ_opt (i : ι) :
      (G.bestResponseMDP κstar i).bellmanOperatorBM
        (G.continuous_bestResponseMDP_cost_right κstar i)
        (G.setwiseContinuous_bestResponseMDP κstar i) (vstar i) = vstar i := by
    ext s
    have : CompactSpace (G.admissible i s) :=
      isCompact_iff_compactSpace.mp (G.isCompact_admissible i s)
    have hfix := (hpstar_fix.2 i s).1
    have hact_cont : Continuous (fun a : A i ↦
        (G.bestResponseMDP κstar i).actionValue (vstar i) s a) :=
      (G.bestResponseMDP κstar i).continuous_actionValue_right
        (G.continuous_bestResponseMDP_cost_right κstar i)
        (G.setwiseContinuous_bestResponseMDP κstar i) (vstar i) s
    have hact_eq (a_i : G.admissible i s) :
        (G.bestResponseMDP κstar i).actionValue (vstar i) s a_i.1 =
          finkEqVal G i pstar s
            (subProbToWeakDual ⟨Measure.dirac a_i, Measure.dirac.isProbabilityMeasure⟩) := by
      let d_ai : WeakDual ℝ (A i →ᵇ ℝ) :=
        subProbToWeakDual ⟨Measure.dirac a_i, Measure.dirac.isProbabilityMeasure⟩
      have hinv_d :
          finkInvSub G i s d_ai = ⟨Measure.dirac a_i, Measure.dirac.isProbabilityMeasure⟩ :=
        subProbToWeakDual_injective (G.isCompact_admissible i s) (finkInvSub_spec G ⟨_, rfl⟩)
      have hdev := G.integral_player_action_value_deviate κstar i
        (Kernel.const S (Measure.dirac a_i.1)) (vstar i) s
      simp only [Kernel.const_apply, integral_dirac] at hdev
      have hmap_pi : Measure.pi (Function.update (fun j ↦ κstar.kernel j s) i
          (Measure.dirac a_i.1)) =
          (Measure.pi fun j ↦ (finkJointMu G i pstar s d_ai j : Measure (G.admissible j s))).map
            (fun a j ↦ (a j).1) := by
        symm
        rw [map_pi_subtype_eq_pi]
        congr 1; funext j
        by_cases hj : j = i
        · subst hj
          simp only [finkJointMu, ↓reduceDIte, Function.update_self, hinv_d]
          exact Measure.map_dirac a_i
        · simp [finkJointMu, hj, κstar, finkPushM]
      have haesm : AEStronglyMeasurable
          (fun a : ∀ j, A j ↦ (G.playerMDP i).actionValue (vstar i) s a)
          ((Measure.pi fun j ↦ (finkJointMu G i pstar s d_ai j : Measure (G.admissible j s))).map
            (fun a j ↦ (a j).1)) :=
        (G.stagePayoffCont i (vstar i) s).continuous.aestronglyMeasurable
      rw [hdev.symm, hmap_pi, integral_map (hmeas_inc s).aemeasurable haesm]
      dsimp only [finkEqVal, finkQfn]
      rw [hv_eq_bm i]
    have hinf_eq :
        (G.bestResponseMDP κstar i).bellmanOperatorBM
          (G.continuous_bestResponseMDP_cost_right κstar i)
          (G.setwiseContinuous_bestResponseMDP κstar i) (vstar i) s =
        finkMinVal G i pstar s := by
      change sInf ((fun a : A i ↦ (G.bestResponseMDP κstar i).actionValue (vstar i) s a) ''
          G.admissible i s) = finkMinVal G i pstar s
      refine le_antisymm ?_ ?_
      · have : Nonempty (probDualSet (G.admissible i s)) :=
          (probDualSet_nonempty (G.nonempty_admissible i s)).to_subtype
        refine le_ciInf fun ⟨d, hd⟩ ↦ ?_
        have hdir : ∫ x : G.admissible i s,
            (G.bestResponseMDP κstar i).actionValue (vstar i) s x.1
              ∂(finkInvSub G i s d : Measure _) = finkEqVal G i pstar s d := by
          let τ : Kernel S (A i) := Kernel.const S (finkPushM G i s (finkInvSub G i s d))
          have : IsMarkovKernel τ := ⟨fun _ ↦ finkPushM_isProb G i s _⟩
          have hdev := G.integral_player_action_value_deviate κstar i τ (vstar i) s
          simp only [τ, Kernel.const_apply] at hdev
          have hmap_pi : Measure.pi (Function.update (fun j ↦ κstar.kernel j s) i
              (finkPushM G i s (finkInvSub G i s d))) =
              (Measure.pi fun j ↦ (finkJointMu G i pstar s d j : Measure (G.admissible j s))).map
                (fun a j ↦ (a j).1) := by
            symm
            rw [map_pi_subtype_eq_pi]
            congr 1; funext j
            by_cases hj : j = i
            · subst hj; simp [finkJointMu, finkPushM]
            · simp [finkJointMu, hj, κstar, finkPushM]
          have heq1 : ∫ x : G.admissible i s,
              (G.bestResponseMDP κstar i).actionValue (vstar i) s x.1
                ∂(finkInvSub G i s d : Measure _) =
              ∫ x : A i, (G.bestResponseMDP κstar i).actionValue (vstar i) s x
                ∂finkPushM G i s (finkInvSub G i s d) :=
            (integral_map continuous_subtype_val.measurable.aemeasurable
              hact_cont.aestronglyMeasurable).symm
          have haesm : AEStronglyMeasurable
              (fun a : ∀ j, A j ↦ (G.playerMDP i).actionValue (vstar i) s a)
              ((Measure.pi fun j ↦ (finkJointMu G i pstar s d j : Measure (G.admissible j s))).map
                (fun a j ↦ (a j).1)) :=
            (G.stagePayoffCont i (vstar i) s).continuous.aestronglyMeasurable
          rw [heq1, hdev.symm, hmap_pi, integral_map (hmeas_inc s).aemeasurable haesm]
          dsimp only [finkEqVal, finkQfn]; rw [hv_eq_bm i]
        rw [← hdir]
        have hbdd : BddBelow ((fun a : A i ↦
            (G.bestResponseMDP κstar i).actionValue (vstar i) s a) '' G.admissible i s) := by
          refine ⟨-((G.bestResponseMDP κstar i).costBound +
            (G.bestResponseMDP κstar i).discount * ‖vstar i‖), ?_⟩
          rintro _ ⟨a, _, rfl⟩
          dsimp only
          linarith [(abs_le.mp ((G.bestResponseMDP κstar i).abs_actionValue_le
            (vstar i) s a)).1]
        have hi : Integrable (fun x : G.admissible i s ↦
            (G.bestResponseMDP κstar i).actionValue (vstar i) s x.1)
            (finkInvSub G i s d : Measure _) :=
          (hact_cont.comp continuous_subtype_val).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        calc sInf ((fun a : A i ↦
                (G.bestResponseMDP κstar i).actionValue (vstar i) s a) '' G.admissible i s)
            = ∫ _ : G.admissible i s, (sInf ((fun a : A i ↦
                (G.bestResponseMDP κstar i).actionValue (vstar i) s a) '' G.admissible i s))
                ∂(finkInvSub G i s d : Measure _) := by
                rw [integral_const, probReal_univ, one_smul]
          _ ≤ ∫ x : G.admissible i s,
                (G.bestResponseMDP κstar i).actionValue (vstar i) s x.1
                  ∂(finkInvSub G i s d : Measure _) :=
              integral_mono (integrable_const _) hi fun x ↦ csInf_le hbdd ⟨x.1, x.2, rfl⟩
      · refine le_csInf ((G.nonempty_admissible i s).image _) ?_
        rintro _ ⟨a, ha, rfl⟩
        dsimp only
        rw [hact_eq ⟨a, ha⟩]
        exact ciInf_le (finkMinVal_bddBelow G i pstar s) ⟨_, ⟨_, rfl⟩⟩
    exact hinf_eq.trans hfix.symm
  refine ⟨κstar, hκ_adm, ?_⟩
  exact (G.coupled_bellman_system_iff_mpe κstar hκ_adm).mpr
    ⟨vstar, fun i ↦ ⟨hκ_eval i, hκ_opt i⟩⟩

/-- **Finite-state Fink–Takahashi stationary MPE existence (`17.15`).** On a finite state space
`S`, finite player set `ι`, state-dependent compact metric Borel continuous action spaces `A i`, and
player-specific discounts `discount i < 1`, tightness holds automatically, so `G` admits a
stationary Markov perfect equilibrium against all admissible full-history randomized behavioral
unilateral deviations for every initial probability measure `μ₀`.
Adapted from [fink1964] (differs from the common-discount statement by allowing player-specific
discounts `discount i < 1` and state-dependent compact metric action sets). -/
@[main_result, cite fink1964 "Equilibrium in a finite-state stochastic n-person game"
  (relation := adapted)]
theorem fink_finite_state_mpe_exists
    [Finite S] [MeasurableSingletonClass S] :
    ∃ (κ : StationaryProfile ι S A),
      (∀ i s, κ.kernel i s (G.admissible i s) = 1) ∧
      (∀ (i : ι) (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
        (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := ∀ j, A j) n × S) (A i))
        [∀ n, IsMarkovKernel (τ_cont n)],
        (∀ s, τ_init s (G.admissible i s) = 1) →
        (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
        ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀],
          G.playerReturn (stationaryHistoryProfile κ) i μ₀ ≤
            G.playerReturn
              (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀) := by
  have := Fintype.ofFinite S
  refine G.fink_takahashi_mpe_exists fun s ε hε ↦ ⟨Finset.univ, fun a ↦ ?_⟩
  simp only [Finset.coe_univ, compl_univ, measure_empty, ENNReal.toReal_zero, hε]

end FinkTakahashiExistence

end OptimizationDynamics.GeneralMarkovGame
