/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MobiusPricing.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import OptimizationDynamics.Foundations.MeasureTheory.CutoffIntegral
import OptimizationDynamics.Meta.Provenance

/-!
# Interim payoff and membership in the Möbius pricing class

The derivative is the sum of the direct sensitivity of both outcomes and a
cutoff term. Membership holds precisely when the direct channel is constant
in the own price and the cutoff channel is affine in that price.
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology

open MeasureTheory intervalIntegral

/-- The interim payoff, with the winning outcome above the cutoff and the losing outcome
below it. -/
noncomputable def twoOutcomePayoff (W L : ℝ → ℝ → ℝ) (g x : ℝ → ℝ) (z : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, L z s * g s) + ∫ s in x z..1, (W z s - L z s) * g s

/-- The integrated direct payoff derivative with the cutoff held fixed. -/
noncomputable def twoOutcomeSensitivity (Wz Lz : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ) (c z : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, Lz z s * g s) + ∫ s in c..1, (Wz z s - Lz z s) * g s

theorem twoOutcomePayoff_eq_outcome_integrals {W L : ℝ → ℝ → ℝ} {g x : ℝ → ℝ}
    (hW : Continuous fun p : ℝ × ℝ ↦ W p.1 p.2 * g p.2)
    (hL : Continuous fun p : ℝ × ℝ ↦ L p.1 p.2 * g p.2) (z : ℝ) :
    twoOutcomePayoff W L g x z =
      (∫ s in (0 : ℝ)..x z, L z s * g s) + ∫ s in x z..1, W z s * g s := by
  have hWc : Continuous (fun s ↦ W z s * g s) :=
    hW.comp (continuous_const.prodMk continuous_id)
  have hLc : Continuous (fun s ↦ L z s * g s) :=
    hL.comp (continuous_const.prodMk continuous_id)
  have hsplit := integral_add_adjacent_intervals (μ := volume) (hLc.intervalIntegrable 0 (x z))
    (hLc.intervalIntegrable (x z) 1)
  unfold twoOutcomePayoff
  simp_rw [sub_mul]
  rw [integral_sub (hWc.intervalIntegrable (x z) 1) (hLc.intervalIntegrable (x z) 1)]
  linarith

theorem twoOutcomePayoff_hasDerivAt {W L Wz Lz : ℝ → ℝ → ℝ} {g x : ℝ → ℝ}
    (hW : Continuous fun p : ℝ × ℝ ↦ W p.1 p.2 * g p.2)
    (hL : Continuous fun p : ℝ × ℝ ↦ L p.1 p.2 * g p.2)
    (hWz : Continuous fun p : ℝ × ℝ ↦ Wz p.1 p.2 * g p.2)
    (hLz : Continuous fun p : ℝ × ℝ ↦ Lz p.1 p.2 * g p.2)
    (hWd : ∀ z s : ℝ, HasDerivAt (fun w ↦ W w s) (Wz z s) z)
    (hLd : ∀ z s : ℝ, HasDerivAt (fun w ↦ L w s) (Lz z s) z)
    {c z u : ℝ} (hx : HasDerivAt x u⁻¹ z) (hxc : x z = c) :
    HasDerivAt (twoOutcomePayoff W L g x)
      (twoOutcomeSensitivity Wz Lz g c z - g c * (W z c - L z c) / u) z := by
  have hbase := intervalIntegral.hasDerivAt_cutoffIntegral hL hLz
    (fun z s ↦ (hLd z s).mul_const (g s)) 1 (hasDerivAt_const z (0 : ℝ)) rfl
  have hnet : Continuous fun p : ℝ × ℝ ↦ (W p.1 p.2 - L p.1 p.2) * g p.2 := by
    simpa only [sub_mul, Pi.sub_def] using hW.sub hL
  have hnetz : Continuous fun p : ℝ × ℝ ↦ (Wz p.1 p.2 - Lz p.1 p.2) * g p.2 := by
    simpa only [sub_mul, Pi.sub_def] using hWz.sub hLz
  have hcut := intervalIntegral.hasDerivAt_cutoffIntegral hnet hnetz
    (fun z s ↦ ((hWd z s).sub (hLd z s)).mul_const (g s)) 1 hx hxc
  convert! hbase.add hcut using 1
  dsimp [twoOutcomeSensitivity]
  simp only [mul_zero, sub_zero, div_eq_mul_inv]
  ring

open Set

/-- Two distinct positive slopes separate the direct and inverse-slope
channels. No allocation or utility representation is assumed. -/
theorem mobius_channels_iff (D N : ℝ → ℝ) (A B μ : ℝ) :
    (∀ z u : ℝ, 0 < u → D z + N z / u = A - B * (z - μ) / u) ↔
      (∀ z, D z = A) ∧ ∀ z, N z = -B * (z - μ) := by
  constructor
  · intro h
    have hN : ∀ z, N z = -B * (z - μ) := by
      intro z
      have h1 := h z 1 zero_lt_one
      have h2 := h z 2 (by norm_num)
      simp only [div_one] at h1 h2
      linarith
    refine ⟨fun z ↦ ?_, hN⟩
    have h1 := h z 1 zero_lt_one
    simp only [div_one] at h1
    linarith [hN z]
  · rintro ⟨hD, hN⟩ z u _
    rw [hD z, hN z]
    ring

/-- An affine strategy realizes any action and positive slope at a fixed
type. It is a probe for a gradient operator, not a restriction on strategies. -/
def affineJet (c z u : ℝ) (s : ℝ) : ℝ := z + u * (s - c)

theorem affineJet_hasDerivAt (c z u s : ℝ) :
    HasDerivAt (affineJet c z u) u s := by
  change HasDerivAt (fun x : ℝ ↦ z + u * (x - c)) u s
  simpa using (((hasDerivAt_id s).sub_const c).const_mul u).const_add z

@[simp] theorem affineJet_at (c z u : ℝ) : affineJet c z u c = z := by
  simp [affineJet]

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### The implied type -/

section ImpliedType

/-- The implied type `x(z) = β⁻¹(z)` of the price `z` against the strategy `β`, clamped to
`[0,1]`: `0` for `z ≤ β 0`, `1` for `z ≥ β 1`, and the inverse (`Function.invFunOn`) in
between. -/
noncomputable def impliedType (β : ℝ → ℝ) (z : ℝ) : ℝ :=
  if z ≤ β 0 then 0 else if β 1 ≤ z then 1 else Function.invFunOn β (Icc 0 1) z

variable {β : ℝ → ℝ}

theorem impliedType_of_le {z : ℝ} (hz : z ≤ β 0) : impliedType β z = 0 := by
  rw [impliedType, ite_eq_left hz]

theorem impliedType_of_ge (hβm : StrictMonoOn β (Icc 0 1)) {z : ℝ} (hz : β 1 ≤ z) :
    impliedType β z = 1 := by
  have h01 : β 0 < β 1 :=
    hβm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  rw [impliedType, ite_eq_right (not_le.2 (h01.trans_le hz)), ite_eq_left hz]

/-- The implied type always lies in `[0,1]` (by the intermediate value theorem in the middle
branch). -/
theorem impliedType_mem_Icc (hβc : ContinuousOn β (Icc 0 1)) (z : ℝ) :
    impliedType β z ∈ Icc (0 : ℝ) 1 := by
  unfold impliedType
  split_ifs with h0 h1
  · exact left_mem_Icc.2 zero_le_one
  · exact right_mem_Icc.2 zero_le_one
  · exact Function.invFunOn_mem
      (intermediate_value_Icc zero_le_one hβc ⟨(not_le.1 h0).le, (not_le.1 h1).le⟩)

/-- The implied type of the price of a type is that type. -/
theorem impliedType_apply (hβm : StrictMonoOn β (Icc 0 1)) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : impliedType β (β c) = c := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  unfold impliedType
  split_ifs with ha hb
  · exact le_antisymm hc.1 ((hβm.le_iff_le hc h0).1 ha)
  · exact le_antisymm ((hβm.le_iff_le h1 hc).1 hb) hc.2
  · exact hβm.injOn.leftInvOn_invFunOn hc

/-- Between `β 0` and `β 1` the implied type is a right inverse of `β`. -/
theorem impliedType_right_inv (hβc : ContinuousOn β (Icc 0 1)) {z : ℝ}
    (hz : z ∈ Ioo (β 0) (β 1)) : β (impliedType β z) = z := by
  rw [impliedType, ite_eq_right (not_le.2 hz.1), ite_eq_right (not_le.2 hz.2)]
  exact Function.invFunOn_eq (intermediate_value_Icc zero_le_one hβc ⟨hz.1.le, hz.2.le⟩)

theorem impliedType_monotoneOn (hβm : StrictMonoOn β (Icc 0 1))
    (hβc : ContinuousOn β (Icc 0 1)) : MonotoneOn (impliedType β) (Ioo (β 0) (β 1)) := by
  intro y₁ hy₁ y₂ hy₂ hle
  rw [← hβm.le_iff_le (impliedType_mem_Icc hβc y₁) (impliedType_mem_Icc hβc y₂),
    impliedType_right_inv hβc hy₁, impliedType_right_inv hβc hy₂]
  exact hle

/-- The implied type is continuous at the price of an interior type. -/
theorem impliedType_continuousAt (hβm : StrictMonoOn β (Icc 0 1))
    (hβc : ContinuousOn β (Icc 0 1)) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (impliedType β) (β c) := by
  have hcI : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine continuousAt_of_monotoneOn_of_image_mem_nhds (impliedType_monotoneOn hβm hβc)
    (Ioo_mem_nhds (hβm h0 hcI hc.1) (hβm hcI h1 hc.2)) ?_
  rw [impliedType_apply hβm hcI]
  refine mem_of_superset (Ioo_mem_nhds hc.1 hc.2) fun t ht ↦ ?_
  have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  exact ⟨β t, ⟨hβm h0 htI ht.1, hβm htI h1 ht.2⟩, impliedType_apply hβm htI⟩

/-- **The inverse derivative.**  If `β'(c) = u ≠ 0` at an interior type, then the implied
type has derivative `u⁻¹` at the price `β c`. -/
theorem impliedType_hasDerivAt (hβm : StrictMonoOn β (Icc 0 1))
    (hβc : ContinuousOn β (Icc 0 1)) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {u : ℝ} (hu : u ≠ 0)
    (hβd : HasDerivAt β u c) : HasDerivAt (impliedType β) u⁻¹ (β c) := by
  have hcI : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine HasDerivAt.of_local_left_inverse (f := β) (impliedType_continuousAt hβm hβc hc) ?_ hu ?_
  · rwa [impliedType_apply hβm hcI]
  · filter_upwards [Ioo_mem_nhds (hβm h0 hcI hc.1) (hβm hcI h1 hc.2)] with y hy
    exact impliedType_right_inv hβc hy

end ImpliedType

/-! ### The interim payoff, the two channels and the class -/

section Model

/-- The interim payoff `π c β z` of a type-`c` player posting `z` against the common
strategy `β`: losing profit `L` against lowest rival types below the implied type, winning
profit `W` above it, weighted by the density `g c` of the lowest rival type. -/
noncomputable def interimPayoff (W L : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) (c : ℝ)
    (β : ℝ → ℝ) (z : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..impliedType β z, L c z s * g c s) +
    ∫ s in impliedType β z..1, W c z s * g c s

/-- The price channel `T c z = ∫_0^c ∂_z L c z s · g c s ds + ∫_c^1 ∂_z W c z s · g c s ds`. -/
noncomputable def priceChannel (W L : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) (c z : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..c, deriv (fun w ↦ L c w s) z * g c s) +
    ∫ s in c..1, deriv (fun w ↦ W c w s) z * g c s

/-- The allocation channel `Δ c z = W c z c − L c z c`: the net profit of winning against
the marginal rival type. -/
def allocationChannel (W L : ℝ → ℝ → ℝ → ℝ) (c z : ℝ) : ℝ :=
  W c z c - L c z c

/-- Regularity of the outcome profits at the own type `c` for the marginal payoff formula. Only
lowest rival types `s ∈ [0,1]` matter: the profits are differentiable in the own price, and
the products of the profits and of their price derivatives with the density are jointly
continuous on `ℝ × [0,1]`. -/
structure PayoffRegular (W L : ℝ → ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) (c : ℝ) : Prop where
  differentiableAt_W : ∀ z : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun w ↦ W c w s) z
  differentiableAt_L : ∀ z : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun w ↦ L c w s) z
  continuousOn_W : ContinuousOn (fun p : ℝ × ℝ ↦ W c p.1 p.2 * g c p.2) (univ ×ˢ Icc 0 1)
  continuousOn_L : ContinuousOn (fun p : ℝ × ℝ ↦ L c p.1 p.2 * g c p.2) (univ ×ˢ Icc 0 1)
  continuousOn_derivW :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun w ↦ W c w p.2) p.1 * g c p.2) (univ ×ˢ Icc 0 1)
  continuousOn_derivL :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun w ↦ L c w p.2) p.1 * g c p.2) (univ ×ˢ Icc 0 1)

/-- A sufficient condition for `PayoffRegular`: the profits are differentiable in the price
with derivatives `Wz`, `Lz`, the profits and these derivatives are jointly continuous on
`ℝ × [0,1]`, and `g c` is continuous on `[0,1]`. -/
theorem PayoffRegular.of_hasDerivAt {W L Wz Lz : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ} {c : ℝ}
    (hWd : ∀ z : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun w ↦ W c w s) (Wz c z s) z)
    (hLd : ∀ z : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun w ↦ L c w s) (Lz c z s) z)
    (hW : ContinuousOn (fun p : ℝ × ℝ ↦ W c p.1 p.2) (univ ×ˢ Icc 0 1))
    (hL : ContinuousOn (fun p : ℝ × ℝ ↦ L c p.1 p.2) (univ ×ˢ Icc 0 1))
    (hWz : ContinuousOn (fun p : ℝ × ℝ ↦ Wz c p.1 p.2) (univ ×ˢ Icc 0 1))
    (hLz : ContinuousOn (fun p : ℝ × ℝ ↦ Lz c p.1 p.2) (univ ×ˢ Icc 0 1))
    (hg : ContinuousOn (g c) (Icc 0 1)) : PayoffRegular W L g c := by
  have hgp : ContinuousOn (fun p : ℝ × ℝ ↦ g c p.2) (univ ×ˢ Icc 0 1) :=
    hg.comp continuousOn_snd fun p hp ↦ hp.2
  exact
    { differentiableAt_W := fun z s hs ↦ (hWd z s hs).differentiableAt
      differentiableAt_L := fun z s hs ↦ (hLd z s hs).differentiableAt
      continuousOn_W := hW.mul hgp
      continuousOn_L := hL.mul hgp
      continuousOn_derivW := (hWz.fun_mul hgp).congr fun p hp ↦ by
        simp only [(hWd p.1 p.2 hp.2).deriv]
      continuousOn_derivL := (hLz.fun_mul hgp).congr fun p hp ↦ by
        simp only [(hLd p.1 p.2 hp.2).deriv] }

end Model

/-! ### The marginal interim payoff -/

section Derivative

variable {W L : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ}

/-- **Marginal interim payoff.**  At an interior type `c`, against a continuous
strictly increasing strategy `β` with `β'(c) = u > 0`,

  `∂_z π c β (β c) = T c (β c) − g c c · Δ c (β c) / u`. See [bichler2026]. -/
@[main_result, cite bichler2026 "Proposition 2.2, direct and allocation channels"]
theorem interimPayoff_hasDerivAt {c : ℝ} (hreg : PayoffRegular W L g c)
    (hc : c ∈ Ioo (0 : ℝ) 1) {β : ℝ → ℝ} (hβm : StrictMonoOn β (Icc 0 1))
    (hβc : ContinuousOn β (Icc 0 1)) {u : ℝ} (hu : 0 < u) (hβd : HasDerivAt β u c) :
    HasDerivAt (interimPayoff W L g c β)
      (priceChannel W L g c (β c) - g c c * allocationChannel W L c (β c) / u) (β c) := by
  have hcI : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  -- Extend the integrands from `s ∈ [0,1]` to all `s` by clamping the rival type.
  have hcm : Continuous fun p : ℝ × ℝ ↦ (p.1, clamp01 p.2) :=
    continuous_fst.prodMk (continuous_clamp01.comp continuous_snd)
  have hmap : ∀ p : ℝ × ℝ, (p.1, clamp01 p.2) ∈ (univ ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    fun p ↦ ⟨mem_univ _, clamp01_mem _⟩
  have hW : Continuous fun p : ℝ × ℝ ↦ W c p.1 (clamp01 p.2) * g c (clamp01 p.2) :=
    hreg.continuousOn_W.comp_continuous hcm hmap
  have hL : Continuous fun p : ℝ × ℝ ↦ L c p.1 (clamp01 p.2) * g c (clamp01 p.2) :=
    hreg.continuousOn_L.comp_continuous hcm hmap
  have hWz : Continuous fun p : ℝ × ℝ ↦
      deriv (fun w ↦ W c w (clamp01 p.2)) p.1 * g c (clamp01 p.2) :=
    hreg.continuousOn_derivW.comp_continuous hcm hmap
  have hLz : Continuous fun p : ℝ × ℝ ↦
      deriv (fun w ↦ L c w (clamp01 p.2)) p.1 * g c (clamp01 p.2) :=
    hreg.continuousOn_derivL.comp_continuous hcm hmap
  have hWd : ∀ z s : ℝ, HasDerivAt (fun w ↦ W c w (clamp01 s))
      (deriv (fun w ↦ W c w (clamp01 s)) z) z :=
    fun z s ↦ (hreg.differentiableAt_W z _ (clamp01_mem s)).hasDerivAt
  have hLd : ∀ z s : ℝ, HasDerivAt (fun w ↦ L c w (clamp01 s))
      (deriv (fun w ↦ L c w (clamp01 s)) z) z :=
    fun z s ↦ (hreg.differentiableAt_L z _ (clamp01_mem s)).hasDerivAt
  have hx := impliedType_hasDerivAt hβm hβc hc hu.ne' hβd
  have hxc := impliedType_apply hβm hcI
  have h := twoOutcomePayoff_hasDerivAt (W := fun z s ↦ W c z (clamp01 s))
    (L := fun z s ↦ L c z (clamp01 s))
    (Wz := fun z s ↦ deriv (fun w ↦ W c w (clamp01 s)) z)
    (Lz := fun z s ↦ deriv (fun w ↦ L c w (clamp01 s)) z)
    (g := fun s ↦ g c (clamp01 s)) hW hL hWz hLz hWd hLd hx hxc
  -- The clamped payoff is the payoff: the implied type lies in `[0,1]`.
  have hpay : interimPayoff W L g c β = twoOutcomePayoff (fun z s ↦ W c z (clamp01 s))
      (fun z s ↦ L c z (clamp01 s)) (fun s ↦ g c (clamp01 s)) (impliedType β) := by
    funext y
    rw [twoOutcomePayoff_eq_outcome_integrals hW hL y]
    have hy := impliedType_mem_Icc hβc y
    simp only [interimPayoff]
    congr 1
    · refine integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hy.1] at hs
      simp only [clamp01_eq ⟨hs.1, hs.2.trans hy.2⟩]
    · refine integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hy.2] at hs
      simp only [clamp01_eq ⟨hy.1.trans hs.1, hs.2⟩]
  -- The clamped sensitivity is the price channel.
  have hsens : twoOutcomeSensitivity (fun z s ↦ deriv (fun w ↦ W c w (clamp01 s)) z)
      (fun z s ↦ deriv (fun w ↦ L c w (clamp01 s)) z) (fun s ↦ g c (clamp01 s)) c (β c)
      = priceChannel W L g c (β c) := by
    have hFW : Continuous fun s ↦ deriv (fun w ↦ W c w (clamp01 s)) (β c) * g c (clamp01 s) :=
      hWz.comp (continuous_const.prodMk continuous_id)
    have hFL : Continuous fun s ↦ deriv (fun w ↦ L c w (clamp01 s)) (β c) * g c (clamp01 s) :=
      hLz.comp (continuous_const.prodMk continuous_id)
    have hsplit := integral_add_adjacent_intervals (μ := volume)
      (hFL.intervalIntegrable 0 c) (hFL.intervalIntegrable c 1)
    have hdiff : (∫ s in c..1, (deriv (fun w ↦ W c w (clamp01 s)) (β c)
        - deriv (fun w ↦ L c w (clamp01 s)) (β c)) * g c (clamp01 s))
        = (∫ s in c..1, deriv (fun w ↦ W c w (clamp01 s)) (β c) * g c (clamp01 s))
          - ∫ s in c..1, deriv (fun w ↦ L c w (clamp01 s)) (β c) * g c (clamp01 s) := by
      simp_rw [sub_mul]
      exact integral_sub (hFW.intervalIntegrable c 1) (hFL.intervalIntegrable c 1)
    have hL0 : (∫ s in (0 : ℝ)..c, deriv (fun w ↦ L c w (clamp01 s)) (β c) * g c (clamp01 s))
        = ∫ s in (0 : ℝ)..c, deriv (fun w ↦ L c w s) (β c) * g c s := by
      refine integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hcI.1] at hs
      simp only [clamp01_eq ⟨hs.1, hs.2.trans hcI.2⟩]
    have hW1 : (∫ s in c..1, deriv (fun w ↦ W c w (clamp01 s)) (β c) * g c (clamp01 s))
        = ∫ s in c..1, deriv (fun w ↦ W c w s) (β c) * g c s := by
      refine integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hcI.2] at hs
      simp only [clamp01_eq ⟨hcI.1.trans hs.1, hs.2⟩]
    simp only [twoOutcomeSensitivity, priceChannel]
    rw [hdiff, ← hL0, ← hW1]
    linarith
  rw [hpay]
  convert h using 1
  rw [hsens, clamp01_eq hcI, allocationChannel]

end Derivative

/-! ### Membership -/

section Membership

variable {W L : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ} {A B μ : ℝ → ℝ}

/-- The affine probe `s ↦ z + u (s − c)` is an admissible strategy for `u > 0`. -/
theorem affineJet_strictMonoOn (c z : ℝ) {u : ℝ} (hu : 0 < u) :
    StrictMonoOn (affineJet c z u) (Icc 0 1) := by
  intro a _ b _ hab
  simp only [affineJet]
  nlinarith

theorem affineJet_continuousOn (c z u : ℝ) : ContinuousOn (affineJet c z u) (Icc 0 1) := by
  have : Continuous (affineJet c z u) := by
    unfold affineJet
    fun_prop
  exact this.continuousOn

/-- **Membership, necessity, at one type.**  Membership forces the two channel identities at every
interior type where the payoff is regular.  Only the affine probes with slopes `1` and `2`
are used. -/
theorem IsMobiusPricingGame.channels (hπ : IsMobiusPricingGame (interimPayoff W L g) A B μ)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hreg : PayoffRegular W L g c) :
    (∀ z, priceChannel W L g c z = A c) ∧
      ∀ z, g c c * allocationChannel W L c z = B c * (z - μ c) := by
  have key : ∀ z u : ℝ, 0 < u → priceChannel W L g c z +
      -(g c c * allocationChannel W L c z) / u = A c - B c * (z - μ c) / u := by
    intro z u hu
    have hm := affineJet_strictMonoOn c z hu
    have hcont := affineJet_continuousOn c z u
    have hd := affineJet_hasDerivAt c z u c
    have h1 := interimPayoff_hasDerivAt hreg hc hm hcont hu hd
    have h2 := hπ c hc _ hm hcont u hu hd
    simp only [affineJet_at] at h1 h2
    rw [neg_div, ← sub_eq_add_neg]
    exact h1.unique h2
  obtain ⟨hT, hN⟩ := (mobius_channels_iff _ _ _ _ _).1 key
  exact ⟨hT, fun z ↦ by linarith [hN z]⟩

/-- **Membership.**  For a game that is regular at every interior type,
`IsMobiusPricingGame π A B μ` holds iff at every interior type the price channel is the
constant `A c` and the allocation channel satisfies `g c c · Δ c z = B c · (z − μ c)`.

The hypothesis `g c c ≠ 0` is not needed in this form (see
`isMobiusPricingGame_iff_affine` for the form that divides by `g c c`). See [bichler2026]. -/
@[main_result, cite bichler2026 "Proposition 2.2, direct and allocation channels"]
theorem isMobiusPricingGame_iff (hreg : ∀ c ∈ Ioo (0 : ℝ) 1, PayoffRegular W L g c) :
    IsMobiusPricingGame (interimPayoff W L g) A B μ ↔
      ∀ c ∈ Ioo (0 : ℝ) 1, (∀ z, priceChannel W L g c z = A c) ∧
        ∀ z, g c c * allocationChannel W L c z = B c * (z - μ c) := by
  constructor
  · intro hπ c hc
    exact hπ.channels hc (hreg c hc)
  · intro h c hc β hβm hβc u hu hβd
    obtain ⟨hT, hΔ⟩ := h c hc
    have h1 := interimPayoff_hasDerivAt (hreg c hc) hc hβm hβc hu hβd
    rwa [hT, hΔ] at h1

/-- **Membership, affine form.** For nonzero `g c c` at interior types, the allocation channel
is affine in the price with slope `B c / g c c` and root `μ c`. See [bichler2026]. -/
@[main_result, cite bichler2026 "Proposition 2.2, direct and allocation channels"]
theorem isMobiusPricingGame_iff_affine (hreg : ∀ c ∈ Ioo (0 : ℝ) 1, PayoffRegular W L g c)
    (hg : ∀ c ∈ Ioo (0 : ℝ) 1, g c c ≠ 0) :
    IsMobiusPricingGame (interimPayoff W L g) A B μ ↔
      ∀ c ∈ Ioo (0 : ℝ) 1, (∀ z, priceChannel W L g c z = A c) ∧
        ∀ z, allocationChannel W L c z = B c / g c c * (z - μ c) := by
  rw [isMobiusPricingGame_iff hreg]
  refine forall₂_congr fun c hc ↦ and_congr_right fun _ ↦ forall_congr' fun z ↦ ?_
  have hgc := hg c hc
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp

end Membership

/-! ### Winner-only games with rival-independent profit -/

section WinnerOnly

/-- If `P · H` and `H` are differentiable at `z` and `P` is continuous there, then
`H z` times the difference quotient of `P` converges to `(P H)'(z) − P(z) H'(z)`.  When
`H z ≠ 0` this is the quotient rule for `P = (P H)/H`; when `H z = 0` it is the product rule
for a merely continuous factor. -/
theorem tendsto_mul_slope_of_hasDerivAt_mul {P H : ℝ → ℝ} {z L h : ℝ}
    (hP : ContinuousAt P z) (hH : HasDerivAt H h z)
    (hPH : HasDerivAt (fun y ↦ P y * H y) L z) :
    Tendsto (fun y ↦ H z * slope P z y) (𝓝[≠] z) (𝓝 (L - P z * h)) := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 hPH
  have h2 := hasDerivAt_iff_tendsto_slope.1 hH
  have h3 : Tendsto P (𝓝[≠] z) (𝓝 (P z)) := hP.tendsto.mono_left nhdsWithin_le_nhds
  refine (h1.sub (h3.mul h2)).congr fun y ↦ ?_
  simp only [slope_def_field]
  ring

/-- **The marginal relation of winner-only games.**  Let the winning profit `P c z` depend
only on the own type and price, and be *continuous* (not necessarily differentiable) in the
price; let losing pay nothing.  If the game is a Möbius pricing game and `g c` is continuous on
`[0,1]` at an interior type `c`, then `g c c · P c z = B c · (z − μ c)` for every price `z`. -/
theorem winnerOnly_marginal_relation {P : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ} {A B μ : ℝ → ℝ}
    (hπ : IsMobiusPricingGame (interimPayoff (fun c z _ ↦ P c z) (fun _ _ _ ↦ 0) g) A B μ)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hg : ContinuousOn (g c) (Icc 0 1))
    (hP : Continuous (P c)) (z : ℝ) : g c c * P c z = B c * (z - μ c) := by
  have hcI : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  -- The winning mass above a type, and its derivative at `c`.
  have hGd : HasDerivAt (fun x ↦ ∫ s in x..1, g c s) (-g c c) c :=
    integral_hasDerivAt_left
      ((hg.mono (Icc_subset_Icc hc.1.le le_rfl)).intervalIntegrable_of_Icc hc.2.le)
      ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo c hc)
      (hg.continuousAt (Icc_mem_nhds hc.1 hc.2))
  have key : ∀ u : ℝ, 0 < u → Tendsto (fun y ↦ (∫ s in c..1, g c s) * slope (P c) z y)
      (𝓝[≠] z) (𝓝 (A c - B c * (z - μ c) / u - P c z * (-g c c * u⁻¹))) := by
    intro u hu
    have hm := affineJet_strictMonoOn c z hu
    have hcont := affineJet_continuousOn c z u
    have hd := affineJet_hasDerivAt c z u c
    have hx := impliedType_hasDerivAt hm hcont hc hu.ne' hd
    have hxc := impliedType_apply hm hcI
    rw [affineJet_at] at hx hxc
    have hH : HasDerivAt (fun y ↦ ∫ s in impliedType (affineJet c z u) y..1, g c s)
        (-g c c * u⁻¹) z := by
      have hGd' : HasDerivAt (fun x ↦ ∫ s in x..1, g c s) (-g c c)
          (impliedType (affineJet c z u) z) := by
        rwa [hxc]
      exact hGd'.comp z hx
    have hpay : interimPayoff (fun c z _ ↦ P c z) (fun _ _ _ ↦ 0) g c (affineJet c z u)
        = fun y ↦ P c y * ∫ s in impliedType (affineJet c z u) y..1, g c s := by
      funext y
      simp [interimPayoff, intervalIntegral.integral_const_mul]
    have hmem := hπ c hc _ hm hcont u hu hd
    rw [hpay, affineJet_at] at hmem
    have := tendsto_mul_slope_of_hasDerivAt_mul hP.continuousAt hH hmem
    rwa [hxc] at this
  have h12 := tendsto_nhds_unique (key 1 one_pos) (key 2 two_pos)
  field_simp at h12
  linarith

end WinnerOnly

end OptimizationDynamics.Game.MobiusPricing
