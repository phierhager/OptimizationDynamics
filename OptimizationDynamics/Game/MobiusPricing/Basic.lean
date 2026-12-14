/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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

/-!
# Coefficients and feasible profiles in Möbius pricing games

A Möbius game is identified by its interim payoff derivative on the
symmetric diagonal. The regular coefficients and geometric constraints
of the pricing dynamics are given separately. See [bichler2026],
Definition 2.1 and Assumption 1.
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology

open MeasureTheory

/-! ### Extension from `[0,1]` to `ℝ` -/

/-- The projection of `ℝ` onto `[0,1]`. -/
def clamp01 (c : ℝ) : ℝ := max 0 (min 1 c)

theorem clamp01_mem (c : ℝ) : clamp01 c ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp01_eq {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : clamp01 c = c := by
  unfold clamp01
  rw [min_eq_right hc.2, max_eq_right hc.1]

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The constant extension of a function on `[0,1]` to `ℝ`. -/
def ext01 (f : ℝ → ℝ) (c : ℝ) : ℝ := f (clamp01 c)

theorem ext01_eq (f : ℝ → ℝ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : ext01 f c = f c := by
  simp [ext01, clamp01_eq hc]

theorem ext01_continuous {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Continuous (ext01 f) :=
  hf.comp_continuous continuous_clamp01 clamp01_mem

/-! ### The loss coordinate -/

/-- The loss coordinate `X(c) = ∫₀ᶜ B`, computed with the constant extension of `B`. -/
noncomputable def lossCoord (B : ℝ → ℝ) (c : ℝ) : ℝ := ∫ x in (0 : ℝ)..c, ext01 B x

theorem lossCoord_hasDerivAt {B : ℝ → ℝ} (hB : ContinuousOn B (Icc 0 1)) (c : ℝ) :
    HasDerivAt (lossCoord B) (ext01 B c) c :=
  ((ext01_continuous hB).integral_hasStrictDerivAt 0 c).hasDerivAt

theorem lossCoord_continuous {B : ℝ → ℝ} (hB : ContinuousOn B (Icc 0 1)) :
    Continuous (lossCoord B) :=
  continuous_iff_continuousAt.mpr fun c ↦ (lossCoord_hasDerivAt hB c).continuousAt

theorem lossCoord_monotoneOn {B : ℝ → ℝ} (hB : ContinuousOn B (Icc 0 1))
    (hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c) : MonotoneOn (lossCoord B) (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (lossCoord_continuous hB).continuousOn
  · exact fun c _ ↦ (lossCoord_hasDerivAt hB c).differentiableAt.differentiableWithinAt
  · intro c hc
    rw [interior_Icc] at hc
    rw [(lossCoord_hasDerivAt hB c).deriv, ext01_eq B ⟨hc.1.le, hc.2.le⟩]
    exact (hBpos c ⟨hc.1.le, hc.2⟩).le

/-! ### Games satisfying Assumption 1 -/

/-- Assumption 1 as a predicate on coefficient functions. This form is useful when transforming
coefficients, for example when rescaling a payoff. `PricingGame` bundles the same assumptions
with the coefficients so a flow or equilibrium statement can take a single model argument. -/
structure CoefficientAssumptions (A B μ : ℝ → ℝ) : Prop where
  continuousOn_A : ContinuousOn A (Icc 0 1)
  continuousOn_B : ContinuousOn B (Icc 0 1)
  continuousOn_μ : ContinuousOn μ (Icc 0 1)
  A_pos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < A c
  B_pos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c
  monotoneOn_μ : MonotoneOn μ (Icc 0 1)

/-- Positive rescaling of `A` and `B` (with a new anchor) preserves the coefficient
assumptions. -/
theorem CoefficientAssumptions.const_mul {A B μ ν : ℝ → ℝ} (h : CoefficientAssumptions A B μ)
    {κ : ℝ} (hκ : 0 < κ) (hνc : ContinuousOn ν (Icc 0 1)) (hνm : MonotoneOn ν (Icc 0 1)) :
    CoefficientAssumptions (fun c ↦ κ * A c) (fun c ↦ κ * B c) ν where
  continuousOn_A := continuousOn_const.mul h.continuousOn_A
  continuousOn_B := continuousOn_const.mul h.continuousOn_B
  continuousOn_μ := hνc
  A_pos := fun c hc ↦ mul_pos hκ (h.A_pos c hc)
  B_pos := fun c hc ↦ mul_pos hκ (h.B_pos c hc)
  monotoneOn_μ := hνm

/-- Coefficients of a Möbius pricing game satisfying Assumption 1 of the paper. -/
structure PricingGame where
  /-- The direct effect of the action on the interim payoff. -/
  A : ℝ → ℝ
  /-- The damping coefficient in the inverse-slope payoff term. -/
  B : ℝ → ℝ
  /-- The anchor giving the smallest feasible action for each type. -/
  μ : ℝ → ℝ
  hAc : ContinuousOn A (Icc 0 1)
  hBc : ContinuousOn B (Icc 0 1)
  hμc : ContinuousOn μ (Icc 0 1)
  hApos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < A c
  hBpos : ∀ c ∈ Ico (0 : ℝ) 1, 0 < B c
  hμ : MonotoneOn μ (Icc 0 1)

/-- Bundle the coefficients and their regularity into the pricing model. -/
def CoefficientAssumptions.toPricingGame {A B μ : ℝ → ℝ} (h : CoefficientAssumptions A B μ) :
    PricingGame :=
  ⟨A, B, μ, h.continuousOn_A, h.continuousOn_B, h.continuousOn_μ,
    h.A_pos, h.B_pos, h.monotoneOn_μ⟩

/-- The unbundled assumptions on the coefficients of a pricing model. -/
theorem PricingGame.coefficientAssumptions (G : PricingGame) : CoefficientAssumptions G.A G.B G.μ :=
  ⟨G.hAc, G.hBc, G.hμc, G.hApos, G.hBpos, G.hμ⟩

namespace PricingGame

variable (G : PricingGame)

/-- The loss coordinate of the game. -/
noncomputable def X : ℝ → ℝ := lossCoord G.B

/-- The cost gap `w(c) = μ(1) − μ(c)`. -/
def w (c : ℝ) : ℝ := G.μ 1 - G.μ c

/-- The cost range `R = w(0)`. -/
def R : ℝ := G.μ 1 - G.μ 0

theorem w_nonneg {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : 0 ≤ G.w c := by
  unfold w
  linarith [G.hμ hc ⟨zero_le_one, le_rfl⟩ hc.2]

theorem w_le_R {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : G.w c ≤ G.R := by
  unfold w R
  linarith [G.hμ ⟨le_rfl, zero_le_one⟩ hc hc.1]

theorem R_nonneg : 0 ≤ G.R := by
  simpa [w, R] using G.w_nonneg ⟨le_rfl, zero_le_one⟩

/-- The direct effect of the top type is nonnegative, by continuity (it may be positive). -/
theorem A_one_nonneg : 0 ≤ G.A 1 := by
  have hcl : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have hsub : closure (Ico (0 : ℝ) 1) ⊆ Icc 0 1 := by rw [closure_Ico zero_ne_one]
  exact ContinuousWithinAt.closure_le (f := fun _ ↦ (0 : ℝ)) (g := G.A) hcl
    continuousWithinAt_const ((G.hAc 1 (hsub hcl)).mono Ico_subset_Icc_self)
    (fun c hc ↦ (G.hApos c hc).le)

/-- A feasible strategy: continuous, nondecreasing, between the anchor and the cap. -/
def Feasible (b : ℝ → ℝ) : Prop :=
  ContinuousOn b (Icc 0 1) ∧ MonotoneOn b (Icc 0 1) ∧
    ∀ c ∈ Icc (0 : ℝ) 1, G.μ c ≤ b c ∧ b c ≤ G.μ 1

theorem Feasible.top {b : ℝ → ℝ} (hb : G.Feasible b) : b 1 = G.μ 1 :=
  le_antisymm (hb.2.2 1 ⟨zero_le_one, le_rfl⟩).2 (hb.2.2 1 ⟨zero_le_one, le_rfl⟩).1

end PricingGame

/-- **Möbius pricing games.**  At every interior type, against every continuous strictly
increasing strategy with slope `u > 0` at that type, the marginal interim payoff at the
equilibrium-path price is `A c − B c · (β c − μ c) / u`. -/
def IsMobiusPricingGame (π : ℝ → (ℝ → ℝ) → ℝ → ℝ) (A B μ : ℝ → ℝ) : Prop :=
  ∀ c ∈ Ioo (0 : ℝ) 1, ∀ β : ℝ → ℝ, StrictMonoOn β (Icc 0 1) → ContinuousOn β (Icc 0 1) →
    ∀ u > 0, HasDerivAt β u c →
      HasDerivAt (π c β) (A c - B c * (β c - μ c) / u) (β c)

end OptimizationDynamics.Game.MobiusPricing
