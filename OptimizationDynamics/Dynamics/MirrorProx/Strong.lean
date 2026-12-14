/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorProx.Basic

/-!
# One-step contraction of mirror-prox under relative strong monotonicity

Suppose that at a point `x⋆` the operator is *strongly variationally stable relative to `ψ`*:
`μ (D(z, x⋆) + D(x⋆, z)) ≤ F z (z - x⋆)` for feasible `z`. This holds when `x⋆` solves the
variational inequality and `F` is `μ`-strongly monotone relative to `ψ` at `x⋆`,
`μ (D(z, x⋆) + D(x⋆, z)) ≤ (F z - F x⋆) (z - x⋆)` (`mul_divergence_add_le_apply_of_isVISolution`).
Together with a *prox stability* estimate `(1 - δ) D(x⋆, x) - C D(z, x) ≤ D(x⋆, z)` that transports
the Bregman distance from the iterate to the extrapolated point, the descent inequality gives the
one-step contraction

`D(x⋆, x⁺) ≤ (1 - η μ (1 - δ)) D(x⋆, x)` whenever `η μ C ≤ 1 - η a` and `η b ≤ 1`.

## Main results

* `mul_divergence_add_le_apply_of_isVISolution`: relative strong monotonicity at a solution gives
  strong variational stability.
* `BregmanRegularizer.divergence_sub_le_of_gradient_le`,
  `BregmanRegularizer.prox_stability_of_gradient_le`: prox stability from a one-sided gradient
  Young estimate `(ψ' z - ψ' x) (x⋆ - z) ≤ θ D(x⋆, z) + C D(z, x)` (supplied, for instance, by
  `BregmanRegularizer.abs_gradient_sub_apply_le_of_lipschitzOnWith`).
* `divergence_mirrorProx_succ_le_mul`: the one-step contraction along the iterates.
-/

@[expose] public section

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Relative strong monotonicity at a solution.** If `x⋆` solves the variational inequality and
`μ (D(z, x⋆) + D(x⋆, z)) ≤ (F z - F x⋆) (z - x⋆)` on `s`, then
`μ (D(z, x⋆) + D(x⋆, z)) ≤ F z (z - x⋆)` on `s`. -/
theorem mul_divergence_add_le_apply_of_isVISolution {ψ : BregmanRegularizer E}
    {F : E → StrongDual ℝ E} {s : Set E} {xStar : E} {μ : ℝ} (hxStar : IsVISolution F s xStar)
    (hμ : ∀ z ∈ s, μ * (ψ.divergence z xStar + ψ.divergence xStar z) ≤
      (F z - F xStar) (z - xStar)) {z : E} (hz : z ∈ s) :
    μ * (ψ.divergence z xStar + ψ.divergence xStar z) ≤ F z (z - xStar) := by
  have h1 := hμ z hz
  have h2 := hxStar.2 hz
  rw [sub_apply] at h1
  linarith

/-- The gradient of a Bregman regularizer is `1`-strongly monotone relative to itself:
`D(z, x) + D(x, z) = (ψ' z - ψ' x) (z - x)`. -/
theorem BregmanRegularizer.one_mul_divergence_add_eq (ψ : BregmanRegularizer E) (z x : E) :
    1 * (ψ.divergence z x + ψ.divergence x z) = (ψ.gradient z - ψ.gradient x) (z - x) := by
  rw [one_mul, ψ.divergence_add_divergence_swap]

namespace BregmanRegularizer

variable (ψ : BregmanRegularizer E) {x z xStar : E} {θ C : ℝ}

/-- **Bregman transport from a gradient Young estimate.** If
`(ψ' z - ψ' x) (x⋆ - z) ≤ θ D(x⋆, z) + C D(z, x)`, then
`D(x⋆, x) - (1 + C) D(z, x) ≤ (1 + θ) D(x⋆, z)`. -/
theorem divergence_sub_le_of_gradient_le
    (h : (ψ.gradient z - ψ.gradient x) (xStar - z) ≤
      θ * ψ.divergence xStar z + C * ψ.divergence z x) :
    ψ.divergence xStar x - (1 + C) * ψ.divergence z x ≤ (1 + θ) * ψ.divergence xStar z := by
  rw [ψ.three_point xStar x z] at h
  linarith

/-- **Prox stability from a gradient Young estimate.** If `θ ≥ 0` and
`(ψ' z - ψ' x) (x⋆ - z) ≤ θ D(x⋆, z) + C D(z, x)`, then
`(1 - δ) D(x⋆, x) - C' D(z, x) ≤ D(x⋆, z)` with `δ = θ / (1 + θ)` and `C' = (1 + C) / (1 + θ)`. -/
theorem prox_stability_of_gradient_le (hθ : 0 ≤ θ)
    (h : (ψ.gradient z - ψ.gradient x) (xStar - z) ≤
      θ * ψ.divergence xStar z + C * ψ.divergence z x) :
    (1 - θ / (1 + θ)) * ψ.divergence xStar x - (1 + C) / (1 + θ) * ψ.divergence z x ≤
      ψ.divergence xStar z := by
  have hpos : 0 < 1 + θ := by linarith
  have h' := ψ.divergence_sub_le_of_gradient_le h
  have e : (1 - θ / (1 + θ)) * ψ.divergence xStar x - (1 + C) / (1 + θ) * ψ.divergence z x =
      (ψ.divergence xStar x - (1 + C) * ψ.divergence z x) / (1 + θ) := by
    field_simp
    ring
  rw [e, div_le_iff₀ hpos]
  linarith

end BregmanRegularizer

variable {P : ProxOracle E} {F : E → StrongDual ℝ E} {η : ℕ → ℝ} {x₀ xStar : E}
  {a b μ C δ : ℝ}

/-- **One-step contraction of mirror-prox.** Let `F` be relatively Lipschitz with constants
`(a, b)` on the feasible set and strongly variationally stable relative to `ψ` at `x⋆ ∈ X`:
`μ (D(z, x⋆) + D(x⋆, z)) ≤ F z (z - x⋆)` for feasible `z`. If at step `t` the prox stability
`(1 - δ) D(x⋆, x t) - C D(z t, x t) ≤ D(x⋆, z t)` holds, `η t, μ ≥ 0`, `η t b ≤ 1` and
`η t μ C ≤ 1 - η t a`, then `D(x⋆, x (t + 1)) ≤ (1 - η t μ (1 - δ)) D(x⋆, x t)`. -/
theorem divergence_mirrorProx_succ_le_mul (hP : P.FirstOrderOptimal) (hx₀ : x₀ ∈ P.feasible)
    (hF : IsRelativelyLipschitzOn P.regularizer a b F P.feasible) (hxStar : xStar ∈ P.feasible)
    (hμ : ∀ z ∈ P.feasible, μ * (P.regularizer.divergence z xStar +
      P.regularizer.divergence xStar z) ≤ F z (z - xStar))
    {t : ℕ} (hη : 0 ≤ η t) (hμ0 : 0 ≤ μ) (hb : η t * b ≤ 1)
    (habsorb : η t * μ * C ≤ 1 - η t * a)
    (hstab : (1 - δ) * P.regularizer.divergence xStar (mirrorProx P F η x₀ t) -
        C * P.regularizer.divergence (mirrorProxPredictor P F η x₀ t) (mirrorProx P F η x₀ t) ≤
      P.regularizer.divergence xStar (mirrorProxPredictor P F η x₀ t)) :
    P.regularizer.divergence xStar (mirrorProx P F η x₀ (t + 1)) ≤
      (1 - η t * μ * (1 - δ)) * P.regularizer.divergence xStar (mirrorProx P F η x₀ t) := by
  have hμ' : ∀ z ∈ P.toOn.domain, μ * P.toOn.regularizer.divergence xStar z ≤
      F z (z - xStar) := fun z hz ↦ by
    have := mul_le_mul_of_nonneg_left (P.regularizer.divergence_nonneg z xStar) hμ0
    have := hμ z hz
    change μ * P.regularizer.divergence xStar z ≤ _
    linarith
  have h := divergence_mirrorProxOn_succ_le_mul (P := P.toOn) hP.toOn hx₀ hF.toOn hxStar hμ' hη
    hμ0 hb habsorb (by rwa [mirrorProxOn_toOn, mirrorProxPredictorOn_toOn])
  rwa [mirrorProxOn_toOn] at h

end OptimizationDynamics
