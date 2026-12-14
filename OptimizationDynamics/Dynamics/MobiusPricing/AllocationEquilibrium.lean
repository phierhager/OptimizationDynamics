/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MobiusPricing.Stationary
public import OptimizationDynamics.Game.MobiusPricing.Allocation.Ties
import OptimizationDynamics.Meta.Provenance

/-!
# Identification of the pricing rest point with the allocation equilibrium

The weighted-tail average and the rest point of the flow satisfy the same terminal
stationarity equation. The tie-rule characterization identifies this profile as
the equilibrium among feasible nondecreasing allocation strategies.
-/

public section

namespace OptimizationDynamics.Game.MobiusPricing.AllocationData

open Set

variable {Q q m : ℝ → ℝ} (hD : AllocationData Q q m)

include hD

/-- The explicit weighted-tail average equals the pricing rest point for the allocation
coefficients. The coefficients enter on the open type interval, with the anchor also specifying
the terminal value. -/
theorem allocRest_eq_pricingRest (G : PricingGame) {κ : ℝ}
    (hA : EqOn G.A (fun c ↦ κ * Q c) (Ioo 0 1))
    (hB : EqOn G.B (fun c ↦ κ * q c) (Ioo 0 1)) (hμ : EqOn G.μ m (Icc 0 1)) :
    EqOn (allocRest Q q m) G.rest (Icc 0 1) := by
  refine eqOn_of_rest_identity (fun c hc ↦ G.hApos c (Ioo_subset_Ico_self hc))
    (fun c hc ↦ (G.hBpos c (Ioo_subset_Ico_self hc)).le)
    hD.allocRest_continuousOn G.rest_continuous.continuousOn
    (fun _ hc ↦ hD.allocRest_hasDerivAt hc)
    (fun _ hc ↦ G.rest_hasDerivAt (Ioo_subset_Ico_self hc)) ?_
    (fun _ hc ↦ G.rest_identity hc) ?_
  · intro c hc
    rw [hA hc, hB hc, hμ (Ioo_subset_Icc_self hc), mul_assoc, hD.allocRest_identity hc, ← mul_assoc]
  · rw [allocRest_one, G.rest_one, hμ (right_mem_Icc.2 zero_le_one)]

/-- **The pricing rest point is the unique allocation equilibrium.** In the allocation case
of [bichler2026], every feasible nondecreasing symmetric equilibrium under an admissible tie
rule agrees with the rest point of the learning flow. The explicit `allocRest` formula gives
existence through `existsUnique_bne_of_tie`. -/
@[main_result, cite bichler2026 "Theorem 2(b), allocation equilibrium equals the rest point"]
theorem allocationGame_rest_eq_unique_symmetric_bne (G : PricingGame) {κ : ℝ} (hκ : 0 < κ)
    (hA : EqOn G.A (fun c ↦ κ * Q c) (Ioo 0 1))
    (hB : EqOn G.B (fun c ↦ κ * q c) (Ioo 0 1)) (hμ : EqOn G.μ m (Icc 0 1))
    (hQs : StrictAntiOn Q (Icc 0 1)) {β P : ℝ → ℝ} (hβm : MonotoneOn β (Icc 0 1))
    (hfeas : ∀ c ∈ Icc (0 : ℝ) 1, m c ≤ β c ∧ β c ≤ m 1) (hP : IsAllocTieRule Q β P)
    (hNE : IsSymmetricBNE (tiePayoff κ m P) m β) : EqOn G.rest β (Icc 0 1) :=
  ((hD.bne_eq_allocRest_of_tie hQs hκ hβm hfeas hP hNE).trans
    (hD.allocRest_eq_pricingRest G hA hB hμ)).symm

end OptimizationDynamics.Game.MobiusPricing.AllocationData
