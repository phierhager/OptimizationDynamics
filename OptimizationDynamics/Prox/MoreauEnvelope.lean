/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Convex
public import Mathlib.Analysis.Calculus.Gradient.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Moreau envelopes

The envelope is the infimum of the scaled proximal objective. Wherever the convex
subdifferential has an everywhere-defined resolvent, the envelope is differentiable and
its gradient is the Yosida approximation.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Prox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Moreau envelope of a function taking the value `+∞` outside its effective domain. -/
noncomputable def moreauEnvelope (γ : ℝ) (f : H → ℝ) (s : Set H) (z : H) : ℝ :=
  sInf (proximalObjective γ f z '' s)

variable {f : H → ℝ} {s : Set H} {J : H → H} {γ : ℝ}

omit [InnerProductSpace ℝ H] in
/-- An attained proximal minimum computes the envelope directly. -/
theorem moreauEnvelope_eq_of_mem_proximalPoints {x p : H}
    (hp : p ∈ proximalPoints γ f s x) :
    moreauEnvelope γ f s x = proximalObjective γ f x p :=
  IsLeast.csInf_eq ⟨mem_image_of_mem _ hp.1, by
    rintro _ ⟨y, hy, rfl⟩
    exact hp.2 hy⟩

/-- The Moreau envelope is the value of the proximal objective at the proximal point. -/
theorem moreauEnvelope_eq_proximalObjective (hf : ConvexOn ℝ s f) (hγ : 0 < γ)
    (hJ : (subdifferentialOn f s).IsResolvent γ J) (z : H) :
    moreauEnvelope γ f s z = proximalObjective γ f z (J z) := by
  have hp := hJ z
  rw [← proximalPoints_eq_resolvent_subdifferentialOn hf hγ] at hp
  exact moreauEnvelope_eq_of_mem_proximalPoints hp

/-- **Moreau envelope gradient.** For a positive proximal parameter, the gradient is
`γ⁻¹ (z - J z)`, with `J` the resolvent of the subdifferential. In the proper closed convex
Hilbert-space setting the resolvent exists by proximal attainment.
See [moreau1965] for differentiability of the envelope. -/
@[main_result, cite moreau1965 "Differentiability of the Moreau envelope" (relation := exact)]
theorem hasGradientAt_moreauEnvelope [CompleteSpace H] (hf : ConvexOn ℝ s f) (hγ : 0 < γ)
    (hJ : (subdifferentialOn f s).IsResolvent γ J) (z : H) :
    HasGradientAt (moreauEnvelope γ f s) (SetValuedOperator.yosida γ J z) z := by
  let e := moreauEnvelope γ f s
  let v := SetValuedOperator.yosida γ J z
  let a := J z
  have hs (x : H) :
      J x ∈ s ∧ IsMinOn (proximalObjective γ f x) s (J x) := by
    have hp := hJ x
    rw [← proximalPoints_eq_resolvent_subdifferentialOn hf hγ] at hp
    exact hp
  have he (x : H) : e x = f (J x) + γ⁻¹ * ‖J x - x‖ ^ 2 / 2 :=
    moreauEnvelope_eq_proximalObjective hf hγ hJ x
  have hez : e z = f a + γ⁻¹ * ‖a - z‖ ^ 2 / 2 := he z
  have hv (d : H) : ⟪v, d⟫_ℝ = -γ⁻¹ * ⟪a - z, d⟫_ℝ := by
    change ⟪γ⁻¹ • (z - a), d⟫_ℝ = _
    rw [real_inner_smul_left, ← neg_sub a z, inner_neg_left, mul_neg, neg_mul]
  have hbound (y : H) : ‖e y - e z - ⟪v, y - z⟫_ℝ‖ ≤ γ⁻¹ * ‖y - z‖ ^ 2 / 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · have hmin : e y ≤ f a + γ⁻¹ * ‖a - y‖ ^ 2 / 2 := by
        rw [he y]
        exact (hs y).2 (hs z).1
      rw [show a - y = (a - z) - (y - z) by abel, norm_sub_sq_real] at hmin
      rw [hez, hv]
      nlinarith only [hmin]
    · let b := J y
      have hsub := (SetValuedOperator.mem_resolvent_iff hγ.ne').mp (hJ z)
      have h : f a + ⟪v, b - a⟫_ℝ ≤ f b := hsub.2 b (hs y).1
      rw [hv] at h
      rw [he y, hez, hv]
      change 0 ≤ f b + γ⁻¹ * ‖b - y‖ ^ 2 / 2 - (f a + γ⁻¹ * ‖a - z‖ ^ 2 / 2) -
        (-γ⁻¹ * ⟪a - z, y - z⟫_ℝ)
      rw [show b - y = (a - z) + (b - a - (y - z)) by abel, norm_add_sq_real,
        inner_sub_right]
      nlinarith only [h, mul_nonneg (inv_nonneg.mpr hγ.le) (sq_nonneg ‖b - a - (y - z)‖)]
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hnear : ∀ᶠ y in 𝓝 z, ‖y - z‖ < 2 * γ * ε := by
    have hball := Metric.ball_mem_nhds z (show 0 < 2 * γ * ε by positivity)
    filter_upwards [hball] with y hy
    simpa only [dist_eq_norm] using Metric.mem_ball.mp hy
  filter_upwards [hnear] with y hy
  refine (hbound y).trans ?_
  have hc : γ⁻¹ * ‖y - z‖ / 2 ≤ ε := by
    rw [div_le_iff₀ (by norm_num), inv_mul_le_iff₀ hγ]
    linarith
  calc
    γ⁻¹ * ‖y - z‖ ^ 2 / 2 = (γ⁻¹ * ‖y - z‖ / 2) * ‖y - z‖ := by ring
    _ ≤ ε * ‖y - z‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)

end OptimizationDynamics.Prox

namespace OptimizationDynamics

export Prox (moreauEnvelope moreauEnvelope_eq_of_mem_proximalPoints
  moreauEnvelope_eq_proximalObjective hasGradientAt_moreauEnvelope)

alias moreauEnvelope_gradient := Prox.hasGradientAt_moreauEnvelope

end OptimizationDynamics
