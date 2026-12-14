/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MobiusPricing.Equilibrium
public import OptimizationDynamics.Dynamics.TransportDamping.StationaryAverage
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import OptimizationDynamics.Meta.Provenance

/-!
# The Möbius pricing stationary strategy

The stationary profile is the integrating-factor average of the anchor.
It satisfies the endpoint condition and is the unique continuous solution
of the terminal stationarity equation.
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology

open TransportDamping MeasureTheory

/-- The rest point of the pair `(A', ν)` with damping `B`. -/
noncomputable def restOf (A' B ν : ℝ → ℝ) : ℝ → ℝ :=
  TransportDamping.stationaryAverage (ext01 A') (ext01 B) (ext01 ν)

theorem clamp01_lt_one {c : ℝ} (hc : c < 1) : clamp01 c < 1 := by
  unfold clamp01
  rw [min_eq_right hc.le]
  exact max_lt zero_lt_one hc

theorem ext01_pos_of_lt {A' : ℝ → ℝ} (hApos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < A' c) :
    ∀ c < (1 : ℝ), 0 < ext01 A' c := fun c hc ↦
  hApos _ ⟨(clamp01_mem c).1, clamp01_lt_one hc⟩

theorem ext01_pos_Ico {B : ℝ → ℝ} (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c) :
    ∀ c ∈ Ico (0 : ℝ) 1, 0 < ext01 B c := fun c hc ↦ by
  rw [ext01_eq B (Ico_subset_Icc_self hc)]
  exact hBpos c hc

theorem ext01_monotoneOn {ν : ℝ → ℝ} (hν : MonotoneOn ν (Icc 0 1)) :
    MonotoneOn (ext01 ν) (Icc 0 1) := fun a ha b hb hab ↦ by
  rw [ext01_eq ν ha, ext01_eq ν hb]
  exact hν ha hb hab

section RestOf

variable {A' B ν : ℝ → ℝ}
  (hAc : ContinuousOn A' (Icc 0 1)) (hApos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < A' c)
  (hBc : ContinuousOn B (Icc 0 1)) (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)
  (hνc : ContinuousOn ν (Icc 0 1)) (hν : MonotoneOn ν (Icc 0 1))

include hAc hApos hBc hBpos hνc hν in
theorem restOf_continuous : Continuous (restOf A' B ν) :=
  TransportDamping.stationaryAverage_continuous (ext01_continuous hAc) (ext01_continuous hBc)
    (ext01_pos_of_lt hApos) (ext01_pos_Ico hBpos) (ext01_continuous hνc) (ext01_monotoneOn hν)

theorem restOf_one : restOf A' B ν 1 = ν 1 := by
  simp [restOf, TransportDamping.stationaryAverage, ext01_eq ν ⟨zero_le_one, le_rfl⟩]

include hAc hApos hBc hBpos hνc in
theorem restOf_hasDerivAt {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (restOf A' B ν) (B c / A' c * (restOf A' B ν c - ν c)) c := by
  have h := TransportDamping.stationaryAverage_hasDerivAt
    (ext01_continuous hAc) (ext01_continuous hBc)
    (ext01_pos_of_lt hApos) (ext01_pos_Ico hBpos) (ext01_continuous hνc) hc.2
  have hc' := Ico_subset_Icc_self hc
  rwa [ext01_eq A' hc', ext01_eq B hc', ext01_eq ν hc'] at h

include hAc hApos hBc hBpos hνc hν in
theorem restOf_bounds {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ν c ≤ restOf A' B ν c ∧ restOf A' B ν c ≤ ν 1 := by
  rcases eq_or_lt_of_le hc.2 with h1 | hlt
  · subst h1
    rw [restOf_one]
    exact ⟨le_rfl, le_rfl⟩
  · have h := TransportDamping.stationaryAverage_bounds
      (ext01_continuous hAc) (ext01_continuous hBc)
      (ext01_pos_of_lt hApos) (ext01_pos_Ico hBpos) (ext01_continuous hνc)
      (ext01_monotoneOn hν) ⟨hc.1, hlt⟩
    rwa [ext01_eq ν hc, ext01_eq ν ⟨zero_le_one, le_rfl⟩] at h

include hAc hApos hBc hBpos hνc hν in
theorem restOf_monotoneOn : MonotoneOn (restOf A' B ν) (Icc 0 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (restOf_continuous hAc hApos hBc hBpos hνc hν).continuousOn
  · intro c hc
    rw [interior_Icc] at hc
    exact (restOf_hasDerivAt hAc hApos hBc hBpos hνc ⟨hc.1.le, hc.2⟩).hasDerivWithinAt
  · intro c hc
    rw [interior_Icc] at hc
    have hb := (restOf_bounds hAc hApos hBc hBpos hνc hν ⟨hc.1.le, hc.2.le⟩).1
    exact mul_nonneg (div_nonneg (hBpos c ⟨hc.1.le, hc.2⟩).le (hApos c ⟨hc.1.le, hc.2⟩).le)
      (sub_nonneg.mpr hb)

end RestOf

/-- **Stability.**  The rest point is `1`-Lipschitz in the anchor. -/
theorem restOf_stability {A' B ν₁ ν₂ : ℝ → ℝ} {δ : ℝ}
    (hAc : ContinuousOn A' (Icc 0 1)) (hApos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < A' c)
    (hBc : ContinuousOn B (Icc 0 1)) (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c)
    (hν₁ : ContinuousOn ν₁ (Icc 0 1)) (hν₂ : ContinuousOn ν₂ (Icc 0 1))
    (h : ∀ c ∈ Icc (0 : ℝ) 1, |ν₁ c - ν₂ c| ≤ δ) :
    ∀ c ∈ Icc (0 : ℝ) 1, |restOf A' B ν₁ c - restOf A' B ν₂ c| ≤ δ :=
  TransportDamping.stationaryAverage_stability (ext01_continuous hAc) (ext01_continuous hBc)
    (ext01_pos_of_lt hApos) (ext01_pos_Ico hBpos) (ext01_continuous hν₁) (ext01_continuous hν₂)
    (fun c hc ↦ by rw [ext01_eq ν₁ hc, ext01_eq ν₂ hc]; exact h c hc)

namespace PricingGame

variable (G : PricingGame)

/-- The rest point `β*` of the game. -/
noncomputable def rest : ℝ → ℝ := restOf G.A G.B G.μ

theorem rest_continuous : Continuous G.rest :=
  restOf_continuous G.hAc G.hApos G.hBc G.hBpos G.hμc G.hμ

theorem rest_one : G.rest 1 = G.μ 1 := restOf_one

theorem rest_hasDerivAt {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    HasDerivAt G.rest (G.B c / G.A c * (G.rest c - G.μ c)) c :=
  restOf_hasDerivAt G.hAc G.hApos G.hBc G.hBpos G.hμc hc

theorem rest_bounds {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : G.μ c ≤ G.rest c ∧ G.rest c ≤ G.μ 1 :=
  restOf_bounds G.hAc G.hApos G.hBc G.hBpos G.hμc G.hμ hc

theorem rest_monotoneOn : MonotoneOn G.rest (Icc 0 1) :=
  restOf_monotoneOn G.hAc G.hApos G.hBc G.hBpos G.hμc G.hμ

/-- **The stationary profile of a Möbius pricing game.** The weighted average satisfies
the terminal stationarity ODE. See [bichler2026], Lemma B.2. -/
@[main_result, cite bichler2026 "Lemma B.2, stationary profile"]
theorem rest_is_stationary : TransportDamping.IsTerminalStationaryProfile G.A G.B G.μ G.rest :=
  ⟨G.rest_continuous.continuousOn, G.rest_one, fun _ hc ↦ G.rest_hasDerivAt hc⟩

end PricingGame

/-! ### Theorem 2(a) for games satisfying Assumption 1 -/

namespace PricingGame

variable (G : PricingGame)

/-- The rest point solves the rest identity on `(0,1)`. -/
theorem rest_identity {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    G.A c * (G.B c / G.A c * (G.rest c - G.μ c)) = G.B c * (G.rest c - G.μ c) := by
  have hA := G.hApos c (Ioo_subset_Ico_self hc)
  field_simp

/-- **Theorem 2(a): every equilibrium in the regular class is the rest point.**  Let `π` be a
Möbius
pricing game with the coefficients of `G`, and let `β` be continuous and strictly increasing
on `[0,1]`, feasible (`G.μ ≤ β ≤ G.μ 1` on `[0,1]`, so `β 1 = G.μ 1`), with derivative
`β' > 0` on `(0,1)`.  If `β` is a symmetric Bayes–Nash equilibrium with feasible deviations,
then `β = G.rest` on `[0,1]`. See [bichler2026]. -/
@[main_result, cite bichler2026 "Theorem 2(a), regular symmetric equilibrium"]
theorem bne_eq_rest {π : ℝ → (ℝ → ℝ) → ℝ → ℝ} (hπ : IsMobiusPricingGame π G.A G.B G.μ)
    {β β' : ℝ → ℝ} (hβc : ContinuousOn β (Icc 0 1)) (hβm : StrictMonoOn β (Icc 0 1))
    (hfeas : ∀ c ∈ Icc (0 : ℝ) 1, G.μ c ≤ β c ∧ β c ≤ G.μ 1)
    (hβd : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt β (β' c) c)
    (hβ' : ∀ c ∈ Ioo (0 : ℝ) 1, 0 < β' c) (hNE : IsSymmetricBNE π G.μ β) :
    EqOn β G.rest (Icc 0 1) := by
  have h1 : (1:ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hβ1 : β 1 = G.μ 1 := le_antisymm (hfeas 1 h1).2 (hfeas 1 h1).1
  exact hNE.eqOn_rest hπ (fun c hc ↦ G.hApos c (Ioo_subset_Ico_self hc))
    (fun c hc ↦ (G.hBpos c (Ioo_subset_Ico_self hc)).le) hβc hβm
    (fun c hc ↦ (hfeas c (Ioo_subset_Icc_self hc)).1) hβ1 hβd hβ'
    G.rest_continuous.continuousOn (fun c hc ↦ G.rest_hasDerivAt (Ioo_subset_Ico_self hc))
    (fun c hc ↦ G.rest_identity hc) G.rest_one

/-- Theorem 2(a) for the class `IsRegularStrategy`. -/
theorem bne_eq_rest_of_regular {π : ℝ → (ℝ → ℝ) → ℝ → ℝ}
    (hπ : IsMobiusPricingGame π G.A G.B G.μ) {β : ℝ → ℝ} (hβ : IsRegularStrategy G.μ β)
    (hNE : IsSymmetricBNE π G.μ β) : EqOn β G.rest (Icc 0 1) :=
  G.bne_eq_rest hπ hβ.continuousOn hβ.strictMonoOn hβ.feasible
    (fun c hc ↦ (hβ.differentiableAt c hc).hasDerivAt) hβ.deriv_pos hNE

end PricingGame

/-! ### A sufficiency tool: single-peaked deviation payoffs -/

/-- **Single-peaked on `[0,1]`.**  If `P` is continuous on `[0,1]` and has derivative `D` on
`(0,1)` with `D ≥ 0` left of `c` and `D ≤ 0` right of `c`, then `P` is maximised at `c`. -/
theorem le_of_hasDerivAt_sign {P D : ℝ → ℝ} {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hcont : ContinuousOn P (Icc 0 1)) (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt P (D x) x)
    (hleft : ∀ x ∈ Ioo (0 : ℝ) 1, x < c → 0 ≤ D x)
    (hright : ∀ x ∈ Ioo (0 : ℝ) 1, c < x → D x ≤ 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, P x ≤ P c := by
  intro x hx
  rcases le_total x c with hxc | hxc
  · have hmono : MonotoneOn P (Icc x c) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hcont.mono (Icc_subset_Icc hx.1 hc.2)) ?_ ?_
      · intro y hy
        rw [interior_Icc] at hy
        exact (hd y ⟨hx.1.trans_lt hy.1, hy.2.trans_le hc.2⟩).differentiableAt
          |>.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt hy.1, hy.2.trans_le hc.2⟩
        rw [(hd y hy01).deriv]
        exact hleft y hy01 hy.2
    exact hmono (left_mem_Icc.2 hxc) (right_mem_Icc.2 hxc) hxc
  · have hanti : AntitoneOn P (Icc c x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hcont.mono (Icc_subset_Icc hc.1 hx.2)) ?_ ?_
      · intro y hy
        rw [interior_Icc] at hy
        exact (hd y ⟨hc.1.trans_lt hy.1, hy.2.trans_le hx.2⟩).differentiableAt
          |>.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨hc.1.trans_lt hy.1, hy.2.trans_le hx.2⟩
        rw [(hd y hy01).deriv]
        exact hright y hy01 hy.1
    exact hanti (left_mem_Icc.2 hxc) (right_mem_Icc.2 hxc) hxc

end OptimizationDynamics.Game.MobiusPricing
