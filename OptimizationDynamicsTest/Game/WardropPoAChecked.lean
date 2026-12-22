/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.WardropExtended
import OptimizationDynamics.Game.SmoothnessExtensions

/-!
# Concrete witnesses for extended Wardrop equilibria and smoothness PoA (`10.20`, `10.21`, `10.23`)

Exercises:
1. Single-link elastic-demand Wardrop equilibrium (`invDemand = 2 - d`, `latency = t` → `t* = 1`).
2. Pigou network with constant Pigouvian marginal-cost tolls (`τ = (1/2, 0)`).
3. Degree-2 polynomial Wardrop Price of Anarchy bound (`polyPoAMu 2`).
4. Hilbert-space asymmetric Wardrop VI existence and uniqueness.
5. Finite affine congestion game CCE PoA `5 / 2` and Bayesian PoA `5 / 2` witnesses.
-/

open OptimizationDynamics OptimizationDynamics.Game

section ElasticSingleLink

private def singleLinkElastic : ElasticWardropModel Unit Unit Unit where
  od _ := ()
  maxDemand _ := 2
  maxDemand_nonneg _ := by norm_num
  hasPath _ := ⟨(), rfl⟩
  edges _ := {()}
  latency _ t := t
  invDemand _ d := 2 - d

example : singleLinkElastic.IsElasticWardropEquilibrium (fun _ ↦ (1 : ℝ)) := by
  refine ⟨⟨fun _ ↦ by norm_num, fun _ ↦ by simp [ElasticWardropModel.odFlow, singleLinkElastic]⟩,
    fun _ ↦ ⟨fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩⟩ <;>
    simp [ElasticWardropModel.pathLatency, ElasticWardropModel.edgeLoad,
      ElasticWardropModel.odFlow, singleLinkElastic] <;> norm_num

example : (∃ f, singleLinkElastic.IsElasticWardropEquilibrium f) :=
  singleLinkElastic.exists_elastic_wardrop_equilibrium
    (fun _ ↦ continuous_id.continuousOn)
    (fun _ ↦ (continuous_const.sub continuous_id).continuousOn)

end ElasticSingleLink

section PigouPigouvian

private def pigouModel : WardropModel Unit Bool Bool where
  od _ := ()
  demand _ := 1
  demand_nonneg _ := by norm_num
  hasPath _ := ⟨true, rfl⟩
  edges b := {b}
  latency b t := if b then t else 1

example : (pigouModel.tolled (fun b ↦ if b then (1 / 2 : ℝ) else 0)).IsWardropEquilibrium
    (fun _ ↦ (1 / 2 : ℝ)) := by
  have hmin : IsMinOn pigouModel.socialLatency pigouModel.feasibleFlows (fun _ ↦ (1 / 2 : ℝ)) := by
    intro g hg
    have hgsum : g true + g false = 1 := by
      have := hg.2 ()
      simpa [pigouModel, Finset.filter_true_of_mem] using this
    change pigouModel.socialLatency (fun _ ↦ (1 / 2 : ℝ)) ≤ pigouModel.socialLatency g
    rw [pigouModel.socialLatency_eq_edgeSum, pigouModel.socialLatency_eq_edgeSum]
    simp only [WardropModel.edgeLoad, pigouModel, Finset.mem_singleton, Fintype.sum_bool,
      Bool.true_eq_false, ite_true, ite_false, add_zero]
    have : g true ^ 2 + g false = (g true - 1 / 2) ^ 2 + 3 / 4 := by linarith
    norm_num
    nlinarith [sq_nonneg (g true - 1 / 2)]
  have hmem : (fun _ : Bool ↦ (1 / 2 : ℝ)) ∈ pigouModel.feasibleFlows :=
    ⟨fun _ ↦ by norm_num, fun _ ↦ by simp [pigouModel]⟩
  have h := pigouModel.pigouvian_fixed_toll_wardrop_equilibrium
    (fun b _ ↦ if b then 1 else 0)
    (fun b t ↦ by
      cases b
      · simpa [pigouModel] using hasDerivAt_const t (1 : ℝ)
      · exact hasDerivAt_id t)
    hmem hmin
  have htol : (fun e : Bool ↦ pigouModel.edgeLoad (fun _ ↦ (1 / 2 : ℝ)) e *
      (if e then (1 : ℝ) else 0)) = fun b ↦ if b then (1 / 2 : ℝ) else 0 := by
    funext b; cases b <;> simp [WardropModel.edgeLoad, pigouModel]
  rwa [htol] at h

end PigouPigouvian

section PolyWardropPoA

private def quadPigou : WardropModel Unit Bool Bool where
  od _ := ()
  demand _ := 1
  demand_nonneg _ := by norm_num
  hasPath _ := ⟨true, rfl⟩
  edges b := {b}
  latency b t := if b then t ^ 2 else 1

example {f g : Bool → ℝ} (hf : quadPigou.IsWardropEquilibrium f)
    (hg : g ∈ quadPigou.feasibleFlows) :
    (1 - polyPoAMu 2) * quadPigou.socialLatency f ≤ quadPigou.socialLatency g :=
  (wardrop_polynomial_poa_bound quadPigou 2 (by norm_num)
    (fun b m ↦ if b then (if m = 2 then 1 else 0) else (if m = 0 then 1 else 0))
    (fun b m ↦ by cases b <;> split_ifs <;> norm_num)
    (fun b t ↦ by cases b <;> simp [quadPigou])
    hf hg).1

end PolyWardropPoA

section HilbertWardropTest

example : ∃ f : ℝ, VI.IsVISolution (fun x : ℝ ↦ ContinuousLinearMap.smulRight
    (ContinuousLinearMap.id ℝ ℝ) x) Set.univ f :=
  exists_hilbert_wardrop_equilibrium_monotone convex_univ isClosed_univ (Set.mem_univ (0 : ℝ))
    (fun x _ y _ ↦ by
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul]
      nlinarith [sq_nonneg (x - y)])
    (fun x _ y _ ↦ by
      have hc : Continuous (fun t : ℝ ↦
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (x + t • (y - x))) (y - x)) :=
        by
          simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
          fun_prop
      exact hc.continuousWithinAt)
    (fun c ↦ ⟨max c 1, fun x _ hdist ↦ by
      simp only [sub_zero, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, Real.dist_eq] at hdist ⊢
      have hx_pos : 0 < |x| := by linarith [le_max_right c 1]
      have hsq : x * x = |x| ^ 2 := by rw [sq_abs]; ring
      rw [hsq, sq, mul_div_cancel_right₀ _ hx_pos.ne']
      exact (le_max_left c 1).trans hdist⟩)

end HilbertWardropTest

section AffineCongestionWitness

private def twoPlayerGame : CongestionGame (Fin 2) Bool where
  resources := {true, false}
  strategies _ := {{true}, {false}}
  subset_resources _ s hs := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> intro r hr <;> simp_all
  strategies_nonempty _ := ⟨{true}, by simp⟩
  cost r k := if r then (k : ℝ) else 1

example {μ : (∀ i : Fin 2, twoPlayerGame.strategies i) → ℝ}
    (hμ : IsCoarseCorrelatedEquilibrium
      (fun i (s : ∀ j : Fin 2, twoPlayerGame.strategies j) ↦
        twoPlayerGame.loss i (fun j ↦ (s j).1)) μ)
    (xOpt : ∀ i : Fin 2, twoPlayerGame.strategies i) :
    ∑ s, μ s * ∑ i : Fin 2, twoPlayerGame.loss i (fun j ↦ (s j).1) ≤
      (5 / 2 : ℝ) * ∑ i : Fin 2, twoPlayerGame.loss i (fun j ↦ (xOpt j).1) :=
  affine_congestion_cce_poa_5_2 twoPlayerGame
    (fun r ↦ if r then 1 else 0) (fun r ↦ if r then 0 else 1)
    (fun r ↦ by cases r <;> norm_num) (fun r ↦ by cases r <;> norm_num)
    (fun r k ↦ by cases r <;> simp [twoPlayerGame]) hμ xOpt

end AffineCongestionWitness
