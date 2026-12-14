/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorProx.Residual
public import OptimizationDynamics.Prox.Euclidean
public import OptimizationDynamics.VI.NaturalResidual
import OptimizationDynamics.Dynamics.MirrorProx.Compatibility

/-!
# Projected extragradient as Euclidean mirror-prox

On a real Hilbert space `H` with the Euclidean regularizer `ψ x = ‖x‖² / 2`, the prox step with dual
input `⟪v, ·⟫` is the projected step `Π_s (x - v)` (`ProxOracle.euclidean_prox_innerSL`), so
mirror-prox for the operator `x ↦ ⟪T x, ·⟫` is the *projected extragradient method* of
[korpelevich1976]:

* `z t = Π_s (x t - η t T (x t))`,
* `x (t + 1) = Π_s (x t - η t T (z t))`.

## Main definitions

* `extragradient s T η x₀`: the projected extragradient iterates.
* `extragradientPredictor s T η x₀`: the extrapolated points.

## Main results

* `mirrorProx_euclidean`, `mirrorProxPredictor_euclidean`: mirror-prox with the Euclidean prox
  oracle is projected extragradient.
* `isRelativelyLipschitzOn_euclidean`: a `K`-Lipschitz operator is relatively Lipschitz with
  constants `(K, K)` for the Euclidean regularizer.
* `lipschitzOnWith_euclidean_gradient`: the Euclidean mirror map is `1`-Lipschitz.
* `proxResidual_euclidean`: the prox residual is the natural residual divided by `|η|`.
* `BregmanRegularizer.euclidean_prox_stability`: the prox stability estimate
  `D(x⋆, x) / 2 - D(z, x) ≤ D(x⋆, z)` of the Euclidean regularizer.

## References

* [korpelevich1976] (source not checked)
-/

@[expose] public section

open scoped InnerProductSpace NNReal

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The *projected extragradient* iterates for the operator `T` on `s` with step sizes `η t`:
`x (t + 1) = Π_s (x t - η t T (Π_s (x t - η t T (x t))))`, with `Π_s = metricProjection s`. -/
noncomputable def extragradient (s : Set H) (T : H → H) (η : ℕ → ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | t + 1 =>
    metricProjection s (extragradient s T η x₀ t -
      η t • T (metricProjection s (extragradient s T η x₀ t - η t • T (extragradient s T η x₀ t))))

/-- The extrapolated points `Π_s (x t - η t T (x t))` of projected extragradient. -/
noncomputable def extragradientPredictor (s : Set H) (T : H → H) (η : ℕ → ℝ) (x₀ : H)
    (t : ℕ) : H :=
  metricProjection s (extragradient s T η x₀ t - η t • T (extragradient s T η x₀ t))

variable [CompleteSpace H] {s : Set H} {hne : s.Nonempty} {hs : IsClosed s}
  {hconv : Convex ℝ s} {T : H → H} {η : ℕ → ℝ} {x₀ : H}

theorem ProxOracle.extrapolate_euclidean (r : ℝ) (x : H) :
    (ProxOracle.euclidean s hne hs hconv).extrapolate (fun x ↦ innerSL ℝ (T x)) r x =
      metricProjection s (x - r • T x) := by
  rw [ProxOracle.extrapolate, ← map_smul, ProxOracle.euclidean_prox_innerSL]

/-- **Mirror-prox with the Euclidean prox oracle is projected extragradient.** -/
theorem mirrorProx_euclidean :
    mirrorProx (ProxOracle.euclidean s hne hs hconv) (fun x ↦ innerSL ℝ (T x)) η x₀ =
      extragradient s T η x₀ := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [mirrorProx_succ, ProxOracle.mirrorProxStep, ProxOracle.extrapolate_euclidean, ← map_smul,
      ProxOracle.euclidean_prox_innerSL, ih]
    rfl

theorem mirrorProxPredictor_euclidean (t : ℕ) :
    mirrorProxPredictor (ProxOracle.euclidean s hne hs hconv) (fun x ↦ innerSL ℝ (T x)) η x₀ t =
      extragradientPredictor s T η x₀ t := by
  rw [mirrorProxPredictor, ProxOracle.extrapolate_euclidean, mirrorProx_euclidean]
  rfl

/-- The projected extragradient iterates from a point of `s` stay in `s`. -/
theorem extragradient_mem (hne : s.Nonempty) (hs : IsClosed s) (hconv : Convex ℝ s) (t : ℕ) :
    extragradient s T η x₀ (t + 1) ∈ s :=
  isMetricProjection_metricProjection hne hs.isComplete hconv |>.mem _

/-- The prox residual of the Euclidean oracle is the natural residual divided by `|η|`. -/
theorem proxResidual_euclidean (r : ℝ) (x : H) :
    (ProxOracle.euclidean s hne hs hconv).proxResidual (fun x ↦ innerSL ℝ (T x)) r x =
      |r|⁻¹ * naturalResidual (metricProjection s) T r x := by
  rw [ProxOracle.proxResidual_eq, ProxOracle.extrapolate_euclidean, naturalResidual]

omit [CompleteSpace H] in
/-- The gradient `x ↦ ⟪x, ·⟫` of the Euclidean regularizer is `1`-Lipschitz. -/
theorem lipschitzOnWith_euclidean_gradient (s : Set H) :
    LipschitzOnWith 1 (BregmanRegularizer.euclidean H).gradient s :=
  LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
    change dist (innerSL ℝ x) (innerSL ℝ y) ≤ _
    rw [dist_eq_norm, ← map_sub, innerSL_apply_norm, ← dist_eq_norm, NNReal.coe_one, one_mul]

omit [CompleteSpace H] in
/-- **Lipschitz operators are relatively Lipschitz for the Euclidean regularizer**, with constants
`(K, K)`. -/
theorem isRelativelyLipschitzOn_euclidean {K : ℝ≥0} (hT : LipschitzOnWith K T s) :
    IsRelativelyLipschitzOn (BregmanRegularizer.euclidean H) K K (fun x ↦ innerSL ℝ (T x)) s := by
  have hL : LipschitzOnWith K (fun x ↦ innerSL ℝ (T x)) s :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [dist_eq_norm, ← map_sub, innerSL_apply_norm, ← dist_eq_norm]
      exact hT.dist_le_mul x hx y hy
  refine isRelativelyLipschitzOn_of_lipschitzOnWith hL
    (BregmanRegularizer.euclidean_coercivePowerOn s) K.2 K.2 (by norm_num) (le_of_eq ?_)
  ring

omit [CompleteSpace H] in
/-- **Prox stability of the Euclidean regularizer**: `D(x⋆, x) / 2 - D(z, x) ≤ D(x⋆, z)`, i.e.
`‖x⋆ - x‖² / 4 ≤ ‖z - x‖² / 2 + ‖x⋆ - z‖² / 2`. -/
theorem BregmanRegularizer.euclidean_prox_stability (xStar x z : H) :
    (1 - 1 / 2) * (euclidean H).divergence xStar x - 1 * (euclidean H).divergence z x ≤
      (euclidean H).divergence xStar z := by
  simp only [euclidean_divergence]
  have e : xStar - x = (xStar - z) + (z - x) := by abel
  have h := norm_add_le (xStar - z) (z - x)
  rw [← e] at h
  nlinarith [norm_nonneg (xStar - z), norm_nonneg (z - x), norm_nonneg (xStar - x),
    sq_nonneg (‖xStar - z‖ - ‖z - x‖)]

end OptimizationDynamics
