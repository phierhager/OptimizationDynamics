/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.History
import OptimizationDynamics.DecisionProcess.Finite.HistoryVerification
import OptimizationDynamics.Meta.Provenance

/-!
# Shapley residual certificates for approximate strategies

A supplied continuation vector need not solve the Shapley equation. The mixed saddle of each
continuation matrix still constructs stationary strategies. Their discounted payoffs against
all full-history behavioral opponents lie on opposite sides of the continuation expectation,
up to the Shapley residual divided by `1-discount`. This gives an approximate saddle certificate
from an arbitrary value approximation, without assuming equilibrium or value convergence.
-/

@[expose] public section

namespace OptimizationDynamics.FiniteZeroSumGame

variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  (G : FiniteZeroSumGame S A B)

/-- Supremum norm of the Shapley Bellman residual at a continuation vector. -/
noncomputable def shapleyResidual (v : S → ℝ) : ℝ := ‖G.shapleyOperator v - v‖

/-- Contraction bounds the residual by `1+discount` times the error to the constructed value. -/
theorem shapleyResidual_le_value_error (v : S → ℝ) :
    G.shapleyResidual v ≤ (1 + G.jointModel.discount) * ‖v - G.value‖ := by
  have hcon : ‖G.shapleyOperator v - G.value‖ ≤ G.jointModel.discount * ‖v - G.value‖ := by
    simpa only [G.value_fixed, dist_eq_norm] using
      G.shapleyOperator_contracting.dist_le_mul v G.value
  calc
    G.shapleyResidual v ≤ ‖G.shapleyOperator v - G.value‖ + ‖G.value - v‖ := by
      simpa only [dist_eq_norm, shapleyResidual] using
        dist_triangle (G.shapleyOperator v) G.value v
    _ ≤ G.jointModel.discount * ‖v - G.value‖ + ‖G.value - v‖ :=
      add_le_add hcon (le_refl _)
    _ = _ := by rw [norm_sub_rev]; ring

/-- A minimizing stationary strategy extracted from the continuation matrix games. -/
noncomputable def minimizingPolicyAt (v : S → ℝ) : StationaryPolicy S (fun _ ↦ A) :=
  fun s ↦ (Game.matrixSaddle (G.actionMatrix v s)).row

/-- A maximizing stationary strategy extracted from the continuation matrix games. -/
noncomputable def maximizingPolicyAt (v : S → ℝ) : StationaryPolicy S (fun _ ↦ B) :=
  fun s ↦ (Game.matrixSaddle (G.actionMatrix v s)).col

/-- The extracted minimizing strategy bounds every opposing one-step mixed action. -/
theorem policyOperator_minimizingPolicyAt_le (v : S → ℝ)
    (q : StationaryPolicy S (fun _ ↦ B)) (s : S) :
    G.jointModel.policyOperator (jointPolicy (G.minimizingPolicyAt v) q) v s ≤
      G.shapleyOperator v s := by
  rw [G.policyOperator_jointPolicy]
  let z := Game.matrixSaddle (G.actionMatrix v s)
  exact z.isSaddle z.row.1 z.row.2 (q s).1 (q s).2

/-- The extracted maximizing strategy bounds every opposing one-step mixed action. -/
theorem le_policyOperator_maximizingPolicyAt (v : S → ℝ)
    (p : StationaryPolicy S (fun _ ↦ A)) (s : S) :
    G.shapleyOperator v s ≤
      G.jointModel.policyOperator (jointPolicy p (G.maximizingPolicyAt v)) v s := by
  rw [G.policyOperator_jointPolicy]
  let z := Game.matrixSaddle (G.actionMatrix v s)
  exact z.isSaddle (p s).1 (p s).2 z.col.1 z.col.2

/-- Upper return certificate for the extracted minimizing strategy against all full-history
behavioral opponents, with the supplied continuation vector as reference. -/
theorem historyValue_minimizingPolicyAt_le_residual (v : S → ℝ)
    (q : HistoryStrategy S A B B) {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    G.historyValue (stationaryHistoryStrategy (G.minimizingPolicyAt v)) q μ ≤
      FiniteProbability.expectation μ v + G.shapleyResidual v / (1 - G.jointModel.discount) := by
  apply G.jointModel.historyReturn_le_of_policyOperator_le_add _ hμ v (G.shapleyResidual v)
  intro n h s
  have hstage := G.policyOperator_minimizingPolicyAt_le v (q n h) s
  have hres : |G.shapleyOperator v s - v s| ≤ G.shapleyResidual v :=
    norm_le_pi_norm (G.shapleyOperator v - v) s
  have hdiff := (abs_sub_le_iff.1 hres).1
  change G.jointModel.policyOperator (jointPolicy (G.minimizingPolicyAt v) (q n h)) v s ≤ _
  linarith

/-- Lower return certificate for the extracted maximizing strategy against all full-history
behavioral opponents. -/
theorem le_historyValue_maximizingPolicyAt_residual (v : S → ℝ)
    (p : HistoryStrategy S A B A) {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    FiniteProbability.expectation μ v - G.shapleyResidual v / (1 - G.jointModel.discount) ≤
      G.historyValue p (stationaryHistoryStrategy (G.maximizingPolicyAt v)) μ := by
  apply G.jointModel.le_historyReturn_of_sub_le_policyOperator _ hμ v (G.shapleyResidual v)
  intro n h s
  have hstage := G.le_policyOperator_maximizingPolicyAt v (p n h) s
  have hres : |G.shapleyOperator v s - v s| ≤ G.shapleyResidual v :=
    norm_le_pi_norm (G.shapleyOperator v - v) s
  have hdiff := (abs_sub_le_iff.1 hres).2
  change _ ≤ G.jointModel.policyOperator (jointPolicy (p n h) (G.maximizingPolicyAt v)) v s
  linarith

/-- Strategies extracted from any continuation vector have a full-history saddle gap at
most twice the Shapley residual divided by `1-discount`. -/
@[main_result, folklore]
theorem history_saddle_gap_le_residual (v : S → ℝ) (p : HistoryStrategy S A B A)
    (q : HistoryStrategy S A B B) {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    G.historyValue (stationaryHistoryStrategy (G.minimizingPolicyAt v)) q μ -
      G.historyValue p (stationaryHistoryStrategy (G.maximizingPolicyAt v)) μ ≤
        2 * G.shapleyResidual v / (1 - G.jointModel.discount) := by
  calc
    _ ≤ (FiniteProbability.expectation μ v +
        G.shapleyResidual v / (1 - G.jointModel.discount)) -
      (FiniteProbability.expectation μ v -
        G.shapleyResidual v / (1 - G.jointModel.discount)) :=
      sub_le_sub (G.historyValue_minimizingPolicyAt_le_residual v q hμ)
        (G.le_historyValue_maximizingPolicyAt_residual v p hμ)
    _ = _ := by ring

/-- The extracted pair's actual expected cost lies within the same residual interval around
the supplied continuation expectation. -/
theorem abs_historyValue_extracted_sub_expectation_le_residual (v : S → ℝ)
    {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    |G.historyValue (stationaryHistoryStrategy (G.minimizingPolicyAt v))
        (stationaryHistoryStrategy (G.maximizingPolicyAt v)) μ -
      FiniteProbability.expectation μ v| ≤
        G.shapleyResidual v / (1 - G.jointModel.discount) := by
  have hu := G.historyValue_minimizingPolicyAt_le_residual v
    (stationaryHistoryStrategy (G.maximizingPolicyAt v)) hμ
  have hl := G.le_historyValue_maximizingPolicyAt_residual v
    (stationaryHistoryStrategy (G.minimizingPolicyAt v)) hμ
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end OptimizationDynamics.FiniteZeroSumGame
