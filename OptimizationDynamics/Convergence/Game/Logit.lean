/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Logit
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Convergence of simultaneous logit response

If the interaction in the scaled score field is small, simultaneous logit
response is a contraction on the product of the simplices.
-/

public section

open Filter Topology Set

namespace OptimizationDynamics.Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)] {ℓ : ι → (∀ j, A j) → ℝ}

/-- Small Lipschitz interaction in each temperature-scaled loss vector gives a logit QRE reached
    by iterating the simultaneous logit map from any feasible starting profile. -/
@[main_result, folklore,
  convergence (problem := regularized) (algorithm := smoothBestResponse) (mode := lastIterate)
    (rate := "Contraction when twice the score Lipschitz constant is below one")]
theorem logitBestResponse_converges_to_qre {τ : ℝ} (hτ : 0 < τ) {K : NNReal} (hK : 2 * K < 1)
    (hscore : ∀ i, LipschitzOnWith K (fun x b ↦ -lossVector ℓ i x b / τ)
      (mixedExtension ℓ).profiles) {x : ∀ j, A j → ℝ} (hx : x ∈ (mixedExtension ℓ).profiles) :
    ∃ y, IsLogitQRE ℓ τ y ∧ Tendsto (fun n ↦ (logitResponse ℓ τ)^[n] x) atTop (𝓝 y) := by
  let S := (mixedExtension ℓ).profiles
  have hS : IsClosed S := by
    have heq : S = Set.pi univ (fun i ↦ simplex (A i)) := by
      ext p
      simp only [S, mem_profiles_mixedExtension, Set.mem_pi, mem_univ, true_implies]
    rw [heq]
    exact isClosed_set_pi fun _ _ ↦ isClosed_simplex
  have hm : MapsTo (logitResponse ℓ τ) S S := fun p _ ↦
    (mem_profiles_mixedExtension ℓ).2 fun i ↦ softmax_mem_simplex _
  have hc : ContractingWith (2 * K) (hm.restrict (logitResponse ℓ τ) S S) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
    change dist (logitResponse ℓ τ p.val) (logitResponse ℓ τ q.val) ≤ (2 * K : NNReal) *
      dist p.val q.val
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have hs := (hscore i).dist_le_mul p.val p.2 q.val q.2
    have hp := (lipschitzWith_softmax (ι := A i)).dist_le_mul
      (fun b ↦ -lossVector ℓ i p.val b / τ) (fun b ↦ -lossVector ℓ i q.val b / τ)
    have h := hp.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    change ‖softmax (fun b ↦ -lossVector ℓ i p.val b / τ) -
      softmax (fun b ↦ -lossVector ℓ i q.val b / τ)‖ ≤ _
    simpa only [dist_eq_norm, NNReal.coe_ofNat, mul_assoc] using h
  obtain ⟨y, _, hy, hconv, _⟩ := ContractingWith.exists_fixedPoint' hS.isComplete hm hc hx
    (edist_ne_top _ _)
  exact ⟨y, ⟨hτ, hy⟩, hconv⟩

end OptimizationDynamics.Game

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Game.exists_logitQRE_tendsto_iterate :=
  Game.logitBestResponse_converges_to_qre

end OptimizationDynamics
