/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Measurability.Init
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
# Hessian metric and mirror flow on a scalar action space

For a fixed type, the derivative of the mirror coordinate equals the
payoff gradient precisely when the primal velocity is the gradient
multiplied by the inverse Hessian.
-/

public section

namespace OptimizationDynamics

open Set Filter Topology

/-- **Pointwise mirror flow equals gradient flow in the Hessian metric.**  Let
`hz` be the derivative of a potential density with second derivative
`hzz > 0` everywhere, and let `β` be continuous at `t`.  Then the mirror flow
`∂_t hz(β) = Φ` holds at `t` iff the metric flow `∂_t β = Φ/hzz(β)` does.
See [bichler2026] for the typewise formulation. -/
@[main_result, cite bichler2026 "Assumption 2, mirror and Riemannian gradient play"
    (relation := generalizes)]
theorem mirrorFlow_iff_hessianMetricFlow {hz hzz β : ℝ → ℝ} {t Φ : ℝ}
    (hd : ∀ z, HasDerivAt hz (hzz z) z) (hpos : ∀ z, 0 < hzz z)
    (hβ : ContinuousAt β t) :
    HasDerivAt (fun τ ↦ hz (β τ)) Φ t ↔ HasDerivAt β (Φ / hzz (β t)) t := by
  constructor
  · intro hf
    have hmono : StrictMono hz :=
      strictMono_of_deriv_pos fun z ↦ (hd z).deriv ▸ hpos z
    have hDcont : ContinuousAt (fun τ ↦ dslope hz (β t) (β τ)) t :=
      (continuousAt_dslope_same.mpr (hd (β t)).differentiableAt).comp hβ
    have hDt : dslope hz (β t) (β t) = hzz (β t) := by
      rw [dslope_same, (hd (β t)).deriv]
    have hDne : ∀ τ, dslope hz (β t) (β τ) ≠ 0 := by
      intro τ
      by_cases hτ : β τ = β t
      · rw [hτ, hDt]
        exact (hpos _).ne'
      · intro h0
        have h := sub_smul_dslope hz (β t) (β τ)
        rw [h0, smul_zero, eq_comm, sub_eq_zero] at h
        exact hτ (hmono.injective h)
    have hslope : ∀ τ, slope (fun τ ↦ hz (β τ)) t τ / dslope hz (β t) (β τ)
        = slope β t τ := by
      intro τ
      have h := sub_smul_dslope hz (β t) (β τ)
      rw [smul_eq_mul] at h
      rw [slope_def_field, slope_def_field, ← h, div_right_comm,
        mul_div_cancel_right₀ _ (hDne τ)]
    rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
    have hDlim : Tendsto (fun τ ↦ dslope hz (β t) (β τ)) (𝓝[≠] t) (𝓝 (hzz (β t))) :=
      hDt ▸ hDcont.tendsto.mono_left nhdsWithin_le_nhds
    exact (hf.div hDlim (hpos _).ne').congr hslope
  · intro h
    have hne := (hpos (β t)).ne'
    exact ((hd (β t)).comp t h).congr_deriv (by field_simp)

end OptimizationDynamics
