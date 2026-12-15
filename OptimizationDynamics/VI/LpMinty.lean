/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Function.Holder
public import OptimizationDynamics.VI.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Positivity.Finset
/-!
# Weighted Minty pairings on Lp spaces

The force uses the payoff-ascent sign. The canonical integral map is defined
for both endpoint exponents; no surjectivity of the L∞ dual map is assumed.
`weightedMinty_iff_isMintySolution` connects this convention to the existing VI API.
-/

@[expose] public section

namespace OptimizationDynamics

open MeasureTheory Set Filter
open scoped Topology

section Pairing

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {p q : ENNReal}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate q p]

/-- A finite real density preserves sigma-finiteness of the base measure. -/
theorem minty_density_sigmaFinite [SigmaFinite ν] (ρ : Ω → ℝ) :
    SigmaFinite (ν.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) := inferInstance

/-- The canonical integral map from `L^q` into the continuous dual of `L^p`.
The definition applies at both endpoint exponents. -/
noncomputable def mintyIntegralMap (g : Lp ℝ q ν) : Lp ℝ p ν →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing ν q p g

theorem mintyIntegralMap_apply (g : Lp ℝ q ν) (v : Lp ℝ p ν) :
    mintyIntegralMap g v = ∫ x, g x * v x ∂ν :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral g v

/-- Weighted Minty on `D`, with `force x` the `L^q` element represented by
`ω_x G[x]`. The underlying measure can already include the density. -/
def WeightedMinty (D : Set (Lp ℝ p ν)) (xstar : Lp ℝ p ν)
    (force : Lp ℝ p ν → Lp ℝ q ν) : Prop :=
  xstar ∈ D ∧ ∀ x ∈ D, mintyIntegralMap (force x) (x - xstar) ≤ 0

/-- Strict weighted Minty requires strictly negative pairing away from `xstar`. -/
def StrictWeightedMinty (D : Set (Lp ℝ p ν)) (xstar : Lp ℝ p ν)
    (force : Lp ℝ p ν → Lp ℝ q ν) : Prop :=
  xstar ∈ D ∧ ∀ x ∈ D, x ≠ xstar → mintyIntegralMap (force x) (x - xstar) < 0

theorem StrictWeightedMinty.weightedMinty {D : Set (Lp ℝ p ν)} {xstar : Lp ℝ p ν}
    {force : Lp ℝ p ν → Lp ℝ q ν} (hm : StrictWeightedMinty D xstar force) :
    WeightedMinty D xstar force := by
  refine ⟨hm.1, fun x hx ↦ ?_⟩
  by_cases h : x = xstar
  · simp [h]
  · exact (hm.2 x hx h).le

/-- Differentiation of a compatible `L^q` trajectory commutes with the canonical
integral pairing, in the norm of the continuous dual. -/
theorem mintyIntegralMap_hasDerivAt {u : ℝ → Lp ℝ q ν} {d : Lp ℝ q ν} {t : ℝ}
    (hu : HasDerivAt u d t) :
    HasDerivAt (fun s ↦ mintyIntegralMap (u s) : ℝ → (Lp ℝ p ν →L[ℝ] ℝ))
      (mintyIntegralMap d) t := by
  exact ((ContinuousLinearMap.mul ℝ ℝ).lpPairing ν q p).hasFDerivAt.comp_hasDerivAt t hu

/-- One sufficient condition for the `L^q` differentiability of a density path:
the scalar errors after subtracting the first-order term are uniformly small
almost everywhere. The conclusion also applies when `q = ∞`. -/
theorem mintyIntegralMap_hasDerivAt_of_ae_remainder [IsFiniteMeasure ν]
    {u : ℝ → Lp ℝ q ν} {d : Lp ℝ q ν} {t : ℝ}
    (hu : ∀ ε > (0 : ℝ), ∀ᶠ h in 𝓝 (0 : ℝ),
      ∀ᵐ x ∂ν, ‖u (t + h) x - u t x - h * d x‖ ≤ ε * ‖h‖) :
    HasDerivAt (fun s ↦ mintyIntegralMap (u s) : ℝ → (Lp ℝ p ν →L[ℝ] ℝ))
      (mintyIntegralMap d) t := by
  apply mintyIntegralMap_hasDerivAt
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := (measureUnivNNReal ν : ℝ) ^ q.toReal⁻¹
  have hM : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  have hM1 : 0 < M + 1 := by positivity
  let η := ε / (M + 1)
  have hη : 0 < η := div_pos hε hM1
  filter_upwards [hu η hη] with h hh
  let y := u (t+h) - u t - h • d
  have hy : ∀ᵐ x ∂ν, ‖y x‖ ≤ η * ‖h‖ := by
    filter_upwards [hh, Lp.coeFn_sub (u (t+h) - u t) (h • d), Lp.coeFn_sub (u (t+h)) (u t),
      Lp.coeFn_smul h d] with x hx hy₁ hy₂ hy₃
    change y x = ((u (t+h)-u t) x) - (h • d) x at hy₁
    change (h • d) x = h * d x at hy₃
    rwa [hy₁, hy₂, hy₃]
  change ‖y‖ ≤ ε * ‖h‖
  have hnorm := Lp.norm_le_of_ae_bound (mul_nonneg hη.le (norm_nonneg h)) hy
  have hmul : M * η ≤ ε := by
    dsimp [η]
    rw [← mul_div_assoc, div_le_iff₀ hM1]
    nlinarith only [hε]
  exact hnorm.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmul (norm_nonneg h))

end Pairing

/-- The pointwise dual velocity for a typewise regularizer with Hessian `hzz`.
Under gradient play, its Minty weight is the product of the Hessian and the
learning weight. -/
theorem typewise_minty_density_deriv {hz hzz β : ℝ → ℝ} {t weight force : ℝ}
    (hh : HasDerivAt hz (hzz (β t)) (β t)) (hβ : HasDerivAt β (weight * force) t) :
    HasDerivAt (fun s ↦ hz (β s)) ((hzz (β t) * weight) * force) t :=
  (hh.comp t hβ).congr_deriv (by ring)


/-- The payoff-ascent sign convention is the ordinary Minty VI for the negative force. -/
theorem weightedMinty_iff_isMintySolution {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate q p] {D : Set (Lp ℝ p ν)} {xstar : Lp ℝ p ν}
    {force : Lp ℝ p ν → Lp ℝ q ν} :
    WeightedMinty D xstar force ↔
      VI.IsMintySolution (fun x ↦ -mintyIntegralMap (force x)) D xstar := by
  constructor
  · rintro ⟨hx, hm⟩
    refine ⟨hx, fun x hxd ↦ ?_⟩
    simpa only [neg_apply, neg_nonneg] using hm x hxd
  · rintro ⟨hx, hm⟩
    refine ⟨hx, fun x hxd ↦ ?_⟩
    simpa only [neg_apply, neg_nonneg] using hm hxd

end OptimizationDynamics
