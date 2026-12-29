/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Differential.ElliottKaltonDPP

/-!
# Tests for Unconditional Elliott–Kalton Dynamic Programming Principle

Concrete smoke tests:
1. Trivial zero-running-cost game flow on `ℝ` (`state = x, runCost = 0, termCost = x`):
   exact `upperVal_dpp_exact` and `lowerVal_dpp_exact` fire unconditionally with zero `hdpp`!
2. Strategy splicing preserves non-anticipativity on `ℝ → ℝ` controls.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Differential.ElliottKaltonDPP

open Set Filter Topology OptimizationDynamics.Game.Differential.ElliottKaltonDPP

/-- Concrete bounded zero-drift game flow on `ℝ` with compact controls `[-1, 1]`. -/
def zeroDriftGame : DiffGameFlow ℝ ℝ ℝ where
  uSet := Icc (-1) 1
  wSet := Icc (-1) 1
  uSet_nonempty := ⟨0, by norm_num⟩
  wSet_nonempty := ⟨0, by norm_num⟩
  state _ x _ _ := x
  runCost _ _ _ _ := 0
  termCost x := max (-1) (min 1 x)
  state_causal _ _ _ _ _ _ _ _ := rfl
  runCost_causal _ _ _ _ _ _ _ _ := rfl
  state_add _ _ _ _ _ := rfl
  runCost_add _ _ _ _ _ := by simp
  state_zero _ _ _ := rfl
  runCost_zero _ _ _ := rfl
  payoff_bdd _ := ⟨1, fun x _ _ _ _ ↦ by
    rw [zero_add, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

/-- Exact unconditional upper-value DPP fires on `zeroDriftGame` with zero `hdpp`! -/
theorem zeroDrift_upper_dpp {t h : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) (x : ℝ) :
    zeroDriftGame.upperVal t x =
      sInf ((fun β ↦ sSup ((fun u ↦
        zeroDriftGame.runCost h x u (β u) +
          zeroDriftGame.upperVal (t - h) (zeroDriftGame.state h x u (β u))) ''
          zeroDriftGame.AdmU)) '' zeroDriftGame.NonantW) :=
  zeroDriftGame.upperVal_dpp_exact hh ht x

/-- Exact unconditional lower-value DPP fires on `zeroDriftGame` with zero `hdpp`! -/
theorem zeroDrift_lower_dpp {t h : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) (x : ℝ) :
    zeroDriftGame.lowerVal t x =
      sSup ((fun α ↦ sInf ((fun w ↦
        zeroDriftGame.runCost h x (α w) w +
          zeroDriftGame.lowerVal (t - h) (zeroDriftGame.state h x (α w) w)) ''
          zeroDriftGame.AdmW)) '' zeroDriftGame.NonantU) :=
  zeroDriftGame.lowerVal_dpp_exact hh ht x

/-- Concrete strategy splicing preserves non-anticipativity on `ℝ → ℝ` controls. -/
theorem splice_id_isNonant {h : ℝ} (hh : 0 ≤ h) :
    IsNonant (fun u : ℝ → ℝ ↦ spliceCtrl h u (shiftCtrl h u)) :=
  spliceStrat_isNonant (H := Unit) (midState := fun _ ↦ ()) hh
    (fun _ _ _ ha ↦ ha) (fun _ _ _ _ ha ↦ ha) (fun _ _ _ ↦ rfl)

end OptimizationDynamics.Test.Game.Differential.ElliottKaltonDPP
