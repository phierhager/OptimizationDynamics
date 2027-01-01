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

/-- Matching pennies zero-sum game (`f = 0`, `L(u, w) = u * w`, `g = 0`, `U = W = {-1, 1}`)
as a genuine `ODEGameData ℝ ℝ ℝ` instance. -/
def matchingPenniesGame : ODEGameData ℝ ℝ ℝ where
  uSet := {(-1 : ℝ), 1}
  wSet := {(-1 : ℝ), 1}
  uSet_ne := ⟨1, by simp⟩
  wSet_ne := ⟨1, by simp⟩
  uSet_compact := (Set.finite_singleton (1 : ℝ)).insert (-1) |>.isCompact
  wSet_compact := (Set.finite_singleton (1 : ℝ)).insert (-1) |>.isCompact
  f _ _ _ := 0
  L _ u w := u * w
  g _ := 0
  M_f := 0
  L_f := 0
  M_L := 1
  L_L := 0
  M_g := 0
  L_g := 0
  hMf := le_rfl
  hLf := le_rfl
  hML := by norm_num
  hLL := le_rfl
  hMg := le_rfl
  hLg := le_rfl
  hf_bd _ _ _ _ _ := by simp
  hf_lip _ _ _ _ _ _ := by simp
  hL_bd _ u hu w hw := by
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> norm_num
  hL_lip _ _ _ _ _ _ := by simp
  hg_bd _ := by simp
  hg_lip _ _ := by simp
  hf_cont _ := continuousOn_const
  hL_cont _ := (continuous_fst.mul continuous_snd).continuousOn

/-- Unconditional viscosity solutions for matching pennies (ZERO `hdpp`, `hsub`, `hsup`!). -/
theorem matchingPennies_lower_isSolution (T : ℝ) :
    OptimizationDynamics.PDE.Viscosity.Multidim.IsLocalSolutionOn
      (fun x _ p ↦ OptimizationDynamics.DifferentialGame.forwardLowerIsaacs
        matchingPenniesGame.f matchingPenniesGame.L
        matchingPenniesGame.uSet matchingPenniesGame.wSet x p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ matchingPenniesGame.ekLowerVal :=
  lowerValue_isLocalSolutionOn_unconditional matchingPenniesGame T

theorem matchingPennies_upper_isSolution (T : ℝ) :
    OptimizationDynamics.PDE.Viscosity.Multidim.IsLocalSolutionOn
      (fun x _ p ↦ OptimizationDynamics.DifferentialGame.forwardUpperIsaacs
        matchingPenniesGame.f matchingPenniesGame.L
        matchingPenniesGame.uSet matchingPenniesGame.wSet x p)
      (Icc 0 T ×ˢ univ) (Ioc 0 T) univ matchingPenniesGame.ekUpperVal :=
  upperValue_isLocalSolutionOn_unconditional matchingPenniesGame T

/-- Matching pennies satisfies `V⁻(t, x) = -t` and `V⁺(t, x) = t` unconditionally, proving
strict separation `V⁻ < V⁺` when the Isaacs condition fails and validating all signs! -/
theorem matchingPennies_values_exact {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    matchingPenniesGame.ekLowerVal t x = -t ∧ matchingPenniesGame.ekUpperVal t x = t := by
  have hrc : ∀ (u w : ℝ → ℝ),
      matchingPenniesGame.runCost t x u w = ∫ s in (0 : ℝ)..t, u s * w s := fun _ _ ↦ rfl
  have hlow_mem : (fun w : ℝ → ℝ ↦ fun s ↦ -w s) ∈ matchingPenniesGame.NonantU := by
    refine ⟨fun _ _ _ _ _ hagree r hr0 hr ↦ by dsimp; rw [hagree r hr0 hr], fun w hw ↦ ?_⟩
    refine ⟨hw.1.neg, fun s ↦ ?_⟩
    rcases hw.2 s with h | h
    · simp [matchingPenniesGame, h]
    · simp [matchingPenniesGame, Set.mem_singleton_iff.mp h]
  have hlow_le : matchingPenniesGame.ekLowerVal t x ≤ -t := by
    have hbd : BddBelow ((fun β ↦ sSup ((fun w ↦ matchingPenniesGame.payoff t x (β w) w) ''
        matchingPenniesGame.AdmW)) '' matchingPenniesGame.NonantU) :=
      ⟨-(1 * t + 0), by
        rintro _ ⟨β, hβ, rfl⟩
        obtain ⟨w₀, hw₀⟩ := matchingPenniesGame.admW_nonempty
        have hlo := (abs_le.mp (matchingPenniesGame.payoff_abs_le ht x (hβ.2 w₀ hw₀) hw₀)).1
        exact hlo.trans (le_csSup ⟨1 * t + 0, by
          rintro _ ⟨w, hw, rfl⟩
          exact (le_abs_self _).trans (matchingPenniesGame.payoff_abs_le ht x (hβ.2 w hw) hw)⟩
          ⟨w₀, hw₀, rfl⟩)⟩
    refine (csInf_le hbd ⟨fun w s ↦ -w s, hlow_mem, rfl⟩).trans ?_
    refine csSup_le (matchingPenniesGame.admW_nonempty.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    dsimp only; unfold ODEGameData.payoff
    rw [hrc]; simp only [matchingPenniesGame, add_zero]
    have heq : (fun s : ℝ ↦ -w s * w s) = fun _ ↦ (-1 : ℝ) := by
      funext s; rcases hw.2 s with h | h
      · simp [h]
      · simp [Set.mem_singleton_iff.mp h]
    rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring_nf; rfl
  have hlow_ge : -t ≤ matchingPenniesGame.ekLowerVal t x := by
    have h := (abs_le.mp (matchingPenniesGame.ekLowerVal_abs_le ht x)).1
    exact (by simp [matchingPenniesGame] : -t = -(matchingPenniesGame.M_L * t +
      matchingPenniesGame.M_g)).trans_le h
  have hup_ge : t ≤ matchingPenniesGame.ekUpperVal t x := by
    have hα_mem : (fun u : ℝ → ℝ ↦ fun s ↦ u s) ∈ matchingPenniesGame.NonantW :=
      ⟨fun _ _ _ _ _ hagree ↦ hagree, fun _ hu ↦ hu⟩
    have hbd : BddAbove ((fun α ↦ sInf ((fun u ↦ matchingPenniesGame.payoff t x u (α u)) ''
        matchingPenniesGame.AdmU)) '' matchingPenniesGame.NonantW) :=
      ⟨1 * t + 0, by
        rintro _ ⟨α, hα, rfl⟩
        obtain ⟨u₀, hu₀⟩ := matchingPenniesGame.admU_nonempty
        have hhi := (le_abs_self _).trans
          (matchingPenniesGame.payoff_abs_le ht x hu₀ (hα.2 u₀ hu₀))
        have hbb_in : BddBelow ((fun u ↦ matchingPenniesGame.payoff t x u (α u)) ''
            matchingPenniesGame.AdmU) := ⟨-(1 * t + 0), by
          rintro _ ⟨u, hu, rfl⟩
          exact (abs_le.mp (matchingPenniesGame.payoff_abs_le ht x hu (hα.2 u hu))).1⟩
        exact (csInf_le hbb_in ⟨u₀, hu₀, rfl⟩).trans hhi⟩
    refine le_trans ?_ (le_csSup hbd ⟨fun u s ↦ u s, hα_mem, rfl⟩)
    refine le_csInf (matchingPenniesGame.admU_nonempty.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only; unfold ODEGameData.payoff
    rw [hrc]; simp only [matchingPenniesGame, add_zero]
    have heq : (fun s : ℝ ↦ u s * u s) = fun _ ↦ (1 : ℝ) := by
      funext s; rcases hu.2 s with h | h
      · simp [h]
      · simp [Set.mem_singleton_iff.mp h]
    rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring_nf; rfl
  have hup_le : matchingPenniesGame.ekUpperVal t x ≤ t := by
    have h := (abs_le.mp (matchingPenniesGame.ekUpperVal_abs_le ht x)).2
    exact h.trans_eq (by simp [matchingPenniesGame])
  exact ⟨le_antisymm hlow_le hlow_ge, le_antisymm hup_le hup_ge⟩

end OptimizationDynamics.Test.Game.Differential.ElliottKaltonDPP
