/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.McKeanVlasovMasterW2

/-!
# Tests for Measure-Dependent McKean–Vlasov `W₂`-Lipschitz & Monotonicity

Concrete smoke tests:
1. Exact Lasry–Lions monotonicity of the non-LQ 3D Fourier interaction kernel `cosKernel`.
2. Non-affineness witness `cos_not_affine`.
3. Explicit coupled FBSDE Lipschitz stability constant at `L = 1, h = 1/4`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.McKeanVlasovMasterW2

open MeasureTheory OptimizationDynamics.McKeanVlasovMasterW2

/-- Exact Lasry–Lions monotonicity of `cosKernel` on `ℝ^3` for any frequency `k` and any two
measures with integrable `cos ⟪k, ·⟫` and `sin ⟪k, ·⟫`. -/
theorem cosKernel_3d_monotone [MeasurableSpace (EuclideanSpace ℝ (Fin 3))]
    (k : EuclideanSpace ℝ (Fin 3))
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 3))}
    (hc₁ : Integrable (fun y ↦ Real.cos (inner ℝ k y)) μ₁)
    (hs₁ : Integrable (fun y ↦ Real.sin (inner ℝ k y)) μ₁)
    (hc₂ : Integrable (fun y ↦ Real.cos (inner ℝ k y)) μ₂)
    (hs₂ : Integrable (fun y ↦ Real.sin (inner ℝ k y)) μ₂) :
    0 ≤ (∫ x, (cosKernel k x μ₁ - cosKernel k x μ₂) ∂μ₁) -
      (∫ x, (cosKernel k x μ₁ - cosKernel k x μ₂) ∂μ₂) :=
  (cosKernel_lasry_lions_monotone k hc₁ hs₁ hc₂ hs₂).2

/-- Concrete coupled FBSDE Lipschitz constant at `L = 1, h = 1/4`: `ΔY ≤ 5 * d₀`. -/
theorem fbsde_lip_unit {d₀ ΔX ΔY : ℝ} (hd₀ : 0 ≤ d₀) (hΔX : 0 ≤ ΔX) (hΔY : 0 ≤ ΔY)
    (h_fwd : ΔX ≤ d₀ + 1 * (1 / 4) * (ΔX + ΔY))
    (h_bwd : ΔY ≤ 1 * ΔX + 1 * (1 / 4) * (ΔX + ΔY)) :
    ΔY ≤ 5 * d₀ := by
  have h := fbsde_small_horizon_lip (L := 1) (h := 1 / 4)
    zero_le_one (by norm_num) hd₀ hΔX hΔY h_fwd h_bwd (by norm_num)
  norm_num at h; exact h

/-- `cos` is provably non-affine (non-LQ). -/
theorem test_cos_non_lq : ¬ ∃ a b : ℝ, ∀ x : ℝ, Real.cos x = a * x + b :=
  cos_not_affine

end OptimizationDynamics.Test.McKeanVlasovMasterW2
