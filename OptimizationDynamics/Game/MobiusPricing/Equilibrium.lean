/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MobiusPricing.PayoffField
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.ENatToNat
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
# From regular symmetric Bayes–Nash equilibrium to the stationary pricing profile

The first-order condition is derived with the actual feasible deviations.
A regular equilibrium cannot be at the lower action boundary at an interior
type, and it therefore satisfies the terminal stationarity equation.
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology

/-! ### Symmetric Bayes–Nash equilibrium -/

/-- **Symmetric Bayes–Nash equilibrium.** `β` is a symmetric Bayes–Nash equilibrium with feasible
deviations: no type
`c ∈ [0,1]` gains by posting any price `z ∈ [μ c, μ 1]` instead of `β c` when all rivals use
`β`. -/
def IsSymmetricBNE (π : ℝ → (ℝ → ℝ) → ℝ → ℝ) (μ : ℝ → ℝ) (β : ℝ → ℝ) : Prop :=
  ∀ c ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (μ c) (μ 1), π c β z ≤ π c β (β c)

/-- An equilibrium against all prices is an equilibrium with feasible deviations. -/
theorem isSymmetricBNE_of_forall {π : ℝ → (ℝ → ℝ) → ℝ → ℝ} {μ β : ℝ → ℝ}
    (h : ∀ c ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, π c β z ≤ π c β (β c)) : IsSymmetricBNE π μ β :=
  fun c hc z _ ↦ h c hc z

/-- The regular class of Theorem 2(a): continuous and strictly increasing on `[0,1]`, feasible
(`μ ≤ β ≤ μ 1` on `[0,1]`, hence `β 1 = μ 1`), and differentiable with positive derivative on
`(0,1)`. -/
structure IsRegularStrategy (μ β : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn β (Icc 0 1)
  strictMonoOn : StrictMonoOn β (Icc 0 1)
  feasible : ∀ c ∈ Icc (0 : ℝ) 1, μ c ≤ β c ∧ β c ≤ μ 1
  differentiableAt : ∀ c ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ β c
  deriv_pos : ∀ c ∈ Ioo (0 : ℝ) 1, 0 < deriv β c

/-! ### Locality: payoffs only see the rivals' strategy on `[0,1]` -/

/-- Membership only depends on the coefficients at interior types. -/
theorem IsMobiusPricingGame.congr_coeff {π : ℝ → (ℝ → ℝ) → ℝ → ℝ} {A B μ A' B' μ' : ℝ → ℝ}
    (hπ : IsMobiusPricingGame π A B μ) (hA : ∀ c ∈ Ioo (0 : ℝ) 1, A c = A' c)
    (hB : ∀ c ∈ Ioo (0 : ℝ) 1, B c = B' c) (hμ : ∀ c ∈ Ioo (0 : ℝ) 1, μ c = μ' c) :
    IsMobiusPricingGame π A' B' μ' := by
  intro c hc β hβm hβc u hu hβd
  have h := hπ c hc β hβm hβc u hu hβd
  rwa [hA c hc, hB c hc, hμ c hc] at h

/-- A price in `[β 0, β 1]` is the price of its implied type (no monotonicity needed). -/
theorem impliedType_spec {β : ℝ → ℝ} (hβc : ContinuousOn β (Icc 0 1)) {z : ℝ}
    (hz : z ∈ Icc (β 0) (β 1)) : β (impliedType β z) = z := by
  by_cases h0 : z ≤ β 0
  · rw [impliedType_of_le h0]
    exact le_antisymm hz.1 h0
  by_cases h1 : β 1 ≤ z
  · rw [impliedType, ite_eq_right h0, ite_eq_left h1]
    exact le_antisymm h1 hz.2
  · exact impliedType_right_inv hβc ⟨lt_of_not_ge h0, lt_of_not_ge h1⟩

/-- Being an equilibrium only depends on the anchor on `[0,1]`. -/
theorem IsSymmetricBNE.congr_anchor {π : ℝ → (ℝ → ℝ) → ℝ → ℝ} {μ μ' β : ℝ → ℝ}
    (h : ∀ c ∈ Icc (0 : ℝ) 1, μ c = μ' c) (hNE : IsSymmetricBNE π μ β) :
    IsSymmetricBNE π μ' β := fun c hc z hz ↦
  hNE c hc z (by rwa [h c hc, h 1 (right_mem_Icc.2 zero_le_one)])

/-! ### The first-order condition -/

/-- **The first-order condition of a regular equilibrium.**  In a Möbius pricing game with
`A > 0` and `B ≥ 0` on `(0,1)`, let `β` be continuous and strictly increasing on `[0,1]`, with
`μ ≤ β` on `(0,1)`, `β 1 = μ 1`, and derivative `β' > 0` on `(0,1)`.  If `β` is a symmetric
equilibrium with feasible deviations, then at every interior type the markup is positive and
`A β' = B (β − μ)`. -/
theorem IsSymmetricBNE.rest_identity {π : ℝ → (ℝ → ℝ) → ℝ → ℝ} {A B μ β β' : ℝ → ℝ}
    (hπ : IsMobiusPricingGame π A B μ)
    (hA : ∀ c ∈ Ioo (0 : ℝ) 1, 0 < A c) (hB : ∀ c ∈ Ioo (0 : ℝ) 1, 0 ≤ B c)
    (hβc : ContinuousOn β (Icc 0 1)) (hβm : StrictMonoOn β (Icc 0 1))
    (hβμ : ∀ c ∈ Ioo (0 : ℝ) 1, μ c ≤ β c) (hβ1 : β 1 = μ 1)
    (hβd : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt β (β' c) c)
    (hβ' : ∀ c ∈ Ioo (0 : ℝ) 1, 0 < β' c)
    (hNE : IsSymmetricBNE π μ β) :
    ∀ c ∈ Ioo (0 : ℝ) 1, μ c < β c ∧ A c * β' c = B c * (β c - μ c) := by
  intro c hc
  have hcI : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hu := hβ' c hc
  -- the price of an interior type is strictly below the cap
  have hlt : β c < μ 1 := hβ1 ▸ hβm hcI (right_mem_Icc.2 zero_le_one) hc.2
  have hd := hπ c hc β hβm hβc (β' c) hu (hβd c hc)
  have hmax : ∀ z ∈ Icc (μ c) (μ 1), π c β z ≤ π c β (β c) := hNE c hcI
  -- from the right, the slopes are `≤ 0`, so the marginal payoff is `≤ 0`
  have hD : A c - B c * (β c - μ c) / β' c ≤ 0 := by
    have hright : Tendsto (slope (π c β) (β c)) (𝓝[>] (β c))
        (𝓝 (A c - B c * (β c - μ c) / β' c)) :=
      (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
        (nhdsWithin_mono _ fun z hz ↦ (show β c < z from hz).ne')
    refine le_of_tendsto hright ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with z hz
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (hmax z ⟨(hβμ c hc).trans hz.1.le, hz.2.le⟩)) (sub_pos.2 hz.1).le
  -- hence the markup is positive: at `β c = μ c` the marginal payoff would be `A c > 0`
  have hpos : 0 < B c * (β c - μ c) := by
    have h1 : 0 < B c * (β c - μ c) / β' c := by linarith [hA c hc]
    have h2 := mul_pos h1 hu
    rwa [div_mul_cancel₀ _ hu.ne'] at h2
  have hmk : μ c < β c := sub_pos.1 (pos_of_mul_pos_right hpos (hB c hc))
  -- an interior maximum: the marginal payoff vanishes
  have hloc : IsLocalMax (π c β) (β c) :=
    Filter.eventually_of_mem (Icc_mem_nhds hmk hlt) hmax
  have h0 := hloc.hasDerivAt_eq_zero hd
  refine ⟨hmk, ?_⟩
  field_simp at h0
  linarith

/-! ### Uniqueness of the rest point on the open interval -/

/-- **Uniqueness.**  Two functions continuous on `[0,1]`, differentiable on `(0,1)` with
`A s' = B (s − μ)` there (`A > 0`, `B ≥ 0` on `(0,1)`), and equal at `1`, agree on `[0,1]`:
the square `h²` of their difference has derivative `2 (B/A) h² ≥ 0` on `(0,1)`, so it is
nondecreasing on `[0,1]` and vanishes at `1`. -/
theorem eqOn_of_rest_identity {A B μ s₁ s₂ s₁' s₂' : ℝ → ℝ}
    (hA : ∀ c ∈ Ioo (0 : ℝ) 1, 0 < A c) (hB : ∀ c ∈ Ioo (0 : ℝ) 1, 0 ≤ B c)
    (h₁c : ContinuousOn s₁ (Icc 0 1)) (h₂c : ContinuousOn s₂ (Icc 0 1))
    (h₁d : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt s₁ (s₁' c) c)
    (h₂d : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt s₂ (s₂' c) c)
    (h₁e : ∀ c ∈ Ioo (0 : ℝ) 1, A c * s₁' c = B c * (s₁ c - μ c))
    (h₂e : ∀ c ∈ Ioo (0 : ℝ) 1, A c * s₂' c = B c * (s₂ c - μ c))
    (h1 : s₁ 1 = s₂ 1) : EqOn s₁ s₂ (Icc 0 1) := by
  have hmono : MonotoneOn (fun c ↦ (s₁ c - s₂ c) ^ 2) (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun c ↦ 2 * (s₁ c - s₂ c) * (s₁' c - s₂' c)) (convex_Icc 0 1)
      ((h₁c.sub h₂c).pow 2)
    · intro c hc
      rw [interior_Icc] at hc ⊢
      have hd := ((h₁d c hc).fun_sub (h₂d c hc)).fun_pow 2
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      push_cast
      ring
    · intro c hc
      rw [interior_Icc] at hc
      have hAc := hA c hc
      have hdiff : s₁' c - s₂' c = B c / A c * (s₁ c - s₂ c) := by
        field_simp
        linarith [h₁e c hc, h₂e c hc]
      rw [hdiff]
      have : 0 ≤ B c / A c := div_nonneg (hB c hc) hAc.le
      nlinarith [sq_nonneg (s₁ c - s₂ c)]
  intro c hc
  have h := hmono hc (right_mem_Icc.2 zero_le_one) hc.2
  have h' : (s₁ c - s₂ c) ^ 2 ≤ 0 := by simpa [h1] using h
  have hz : (s₁ c - s₂ c) ^ 2 = 0 := le_antisymm h' (sq_nonneg _)
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hz)

/-- **Every regular equilibrium is the solution of the rest identity.**  The general form of
Theorem 2(a): no game structure beyond `A > 0`, `B ≥ 0` on `(0,1)` is used, and `s` is any
continuous
solution of `A s' = B (s − μ)` on `(0,1)` with `s 1 = μ 1`. -/
theorem IsSymmetricBNE.eqOn_rest {π : ℝ → (ℝ → ℝ) → ℝ → ℝ} {A B μ β β' s s' : ℝ → ℝ}
    (hπ : IsMobiusPricingGame π A B μ)
    (hA : ∀ c ∈ Ioo (0 : ℝ) 1, 0 < A c) (hB : ∀ c ∈ Ioo (0 : ℝ) 1, 0 ≤ B c)
    (hβc : ContinuousOn β (Icc 0 1)) (hβm : StrictMonoOn β (Icc 0 1))
    (hβμ : ∀ c ∈ Ioo (0 : ℝ) 1, μ c ≤ β c) (hβ1 : β 1 = μ 1)
    (hβd : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt β (β' c) c)
    (hβ' : ∀ c ∈ Ioo (0 : ℝ) 1, 0 < β' c) (hNE : IsSymmetricBNE π μ β)
    (hsc : ContinuousOn s (Icc 0 1)) (hsd : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt s (s' c) c)
    (hse : ∀ c ∈ Ioo (0 : ℝ) 1, A c * s' c = B c * (s c - μ c)) (hs1 : s 1 = μ 1) :
    EqOn β s (Icc 0 1) :=
  eqOn_of_rest_identity hA hB hβc hsc hβd hsd
    (fun c hc ↦ (hNE.rest_identity hπ hA hB hβc hβm hβμ hβ1 hβd hβ' c hc).2) hse
    (hβ1.trans hs1.symm)

end OptimizationDynamics.Game.MobiusPricing
