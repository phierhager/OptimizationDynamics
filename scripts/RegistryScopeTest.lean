/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.MobiusPricing.LocalWeightedMinty
import Mathlib.Tactic

/-! A verification example for the proposed coefficient-level generalization. This file
checks scope; it does not attest novelty or add a new theorem to the result registry. -/

open Set
open OptimizationDynamics.Game.MobiusPricing

private noncomputable def exampleProfile (c : ℝ) : ℝ := (c + 1) / 2

-- The hypotheses permit A = 1, B(c) = 1/(1-c), b(c) = (c+1)/2.
example {ω : ℝ × ℝ → ℝ} (hω : ContinuousOn ω mintyWeightDomain)
    (hωpos : ∀ p ∈ mintyWeightDomain, 0 < ω p) {ε : ℝ} (hε : 0 < ε) :
    LocalWeightedMintyWitness (fun _ ↦ 1) (fun c ↦ 1 / (1 - c)) exampleProfile ω ε := by
  apply local_weighted_minty_failure (s := fun _ ↦ 1 / 2) (by fun_prop)
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun c hc ↦ ne_of_gt (sub_pos.mpr hc.2))) (by unfold exampleProfile; fun_prop) (by fun_prop)
  · intro c _
    convert! ((hasDerivAt_id c).add_const (1 : ℝ)).div_const (2 : ℝ) using 1
  · intro c _
    norm_num
  · intro c _
    norm_num
  · intro c hc
    dsimp [exampleProfile]
    constructor <;> linarith [hc.1, hc.2]
  · intro c hc
    dsimp [exampleProfile]
    constructor <;> linarith [hc.1, hc.2]
  · intro c hc
    dsimp [exampleProfile]
    field_simp [ne_of_gt (sub_pos.mpr hc.2)]
    ring
  · exact hω
  · exact hωpos
  · exact hε

-- Auction coefficients A = S^(n-1), B = (n-1) S^(n-2) f with S' = -f satisfy
-- B = -A'. This example violates that identity at every interior point.
example {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    -(deriv (fun _ : ℝ ↦ (1 : ℝ)) c) ≠ 1 / (1 - c) := by
  simp only [deriv_const, neg_zero]
  exact ne_of_lt (one_div_pos.mpr (sub_pos.mpr hc.2))

-- The coefficient identity used in the scope comparison is itself checked here.
example {S : ℝ → ℝ} {f c : ℝ} (n : ℕ) (hS : HasDerivAt S (-f) c) :
    -(deriv (fun x ↦ S x ^ (n - 1)) c) = (n - 1 : ℕ) * S c ^ (n - 2) * f := by
  change -(deriv (S ^ (n - 1)) c) = (n - 1 : ℕ) * S c ^ (n - 2) * f
  rw [(hS.pow (n - 1)).deriv]
  simp only [Nat.sub_sub]
  ring
