/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OnlineLearning.FTRL
public import OptimizationDynamics.Dynamics.ProjectedPopov
public import OptimizationDynamics.Prox.Euclidean
import OptimizationDynamics.Meta.Provenance

/-!
# Projected Popov as optimistic mirror descent

Past extragradient caches the previous observation to form a prediction.
It takes one new observation at the predicted point and updates from the old
anchor. The Euclidean realization uses two projections and one oracle call.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The state consists of the anchor and the previous dual observation. -/
def pastMirrorProxStep (P : ProxOracleOn E) (F : E → StrongDual ℝ E) (η : ℝ)
    (p : E × StrongDual ℝ E) : E × StrongDual ℝ E :=
  let v := F (P.prox p.1 (η • p.2))
  (P.prox p.1 (η • v), v)

/-- Optimistic mirror descent with the previous oracle observation as prediction
    produces the query points of past mirror-prox. This is the prox formulation
    of past extragradient with equal steps as in [hsieh2019]. -/
@[main_result, cite hsieh2019 "Past extragradient and optimistic methods" (relation := generalizes)]
theorem pastMirrorProx_query_eq_optimisticMirrorDescentOn
    (P : ProxOracleOn E) (F : E → StrongDual ℝ E) (η : ℝ)
    (p₀ : E × StrongDual ℝ E) (n : ℕ) :
    let p := fun k ↦ (pastMirrorProxStep P F η)^[k] p₀
    let query := fun k ↦ P.prox (p k).1 (η • (p k).2)
    query n = optimisticMirrorDescentOn P p₀.1 (fun k ↦ η • F (query k))
      (fun k ↦ η • (p k).2) n := by
  let p := fun k ↦ (pastMirrorProxStep P F η)^[k] p₀
  let query := fun k ↦ P.prox (p k).1 (η • (p k).2)
  have heq (k : ℕ) : (p k).1 =
      mirrorDescentOn P (fun j _ ↦ η • F (query j)) (fun _ ↦ 1) p₀.1 k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [mirrorDescentOn_succ, one_smul, ← ih]
      change ((pastMirrorProxStep P F η)^[k + 1] p₀).1 = _
      rw [Function.iterate_succ_apply']
      rfl
  change query n = _
  unfold optimisticMirrorDescentOn
  rw [← heq]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The projected Popov state of [hsieh2019] contains the previous query. Evaluating the
field there and identifying the result with a covector gives the state of
past mirror-prox with the Euclidean oracle. -/
@[main_result, cite hsieh2019 "Past extragradient update on a closed convex feasible set"
  (relation := exact)]
theorem projectedPopovStep_semiconj_pastMirrorProxStep
    {s : Set H} (hne : s.Nonempty) (hs : IsClosed s) (hconv : Convex ℝ s) (F : H → H) (η : ℝ) :
    Function.Semiconj (fun p : H × H ↦ (p.1, innerSL ℝ (F p.2)))
      (projectedPopovStep η (metricProjection s) F)
      (pastMirrorProxStep (ProxOracle.euclidean s hne hs hconv).toOn
        (fun p ↦ innerSL ℝ (F p)) η) := by
  intro p
  simp only [projectedPopovStep, projectedPopovQuery, pastMirrorProxStep, ProxOracle.toOn_prox,
    ← map_smul, ProxOracle.euclidean_prox_innerSL]

alias VI.projectedPastExtragradientStep_semiconj_pastMirrorProxStep :=
  projectedPopovStep_semiconj_pastMirrorProxStep

end OptimizationDynamics
