/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.GlobalMultiSDE
import OptimizationDynamics.Meta.Provenance

/-! # Continuous-Time Controlled Multidimensional SDE Interface (`4.01`)

This module extends the unified controlled stochastic process framework (`4.01`) to continuous-time
controlled multidimensional Itô SDEs driven by `m`-dimensional orthogonal filtered Brownian motion:

`dX_t = b(t, ω, X_t, u_t) dt + ∑_{j=1}^m σ_j(t, ω, X_t, u_t) dW^j_t`.

* `ControlledMultiSDEData ℱ μ d m U`: predictable drift and diffusion coefficients depending on
  time `t`, outcome `ω`, state `x ∈ ℝ^d`, and control `u ∈ U`, with uniform spatial Lipschitz
  bounds, predictability under composition with predictable `(X, u)`, and `L²_loc` anchor bounds.
* `AdmissibleControl ℱ U`: strongly predictable control process `u : ℝ≥0 → Ω → U` with pointwise
  constraint membership `u t ω ∈ constraint t ω`.
* `ControlledMultiSDEData.toNonautonomousData`: instantiates `NonautonomousMultiSDEData` for any
  admissible control `u`.
* `existsUnique_controlled_multi_sde`: global `[0, ∞)` existence and pathwise uniqueness of
  path-continuous strong solutions for every admissible control `u` and `ℱ₀`-measurable `L²`
  initial state `X₀`.
* `controlled_multi_sde_l2_moment_bound`: exponential `L²` moment bound on any finite horizon.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open MathFin.FilteredIto.CommonPredictable
open scoped ENNReal NNReal

namespace OptimizationDynamics.Probability.Multidim

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {d m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A strongly predictable admissible control process taking values in `constraint t ω`. -/
structure AdmissibleControl (ℱ : Filtration ℝ≥0 mΩ) (U : Type*)
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (constraint : ℝ≥0 → Ω → Set U) where
  /-- Control process `u(t, ω)`. -/
  control : ℝ≥0 → Ω → U
  /-- Progressive/predictable measurability of the control process. -/
  predictable : IsStronglyPredictable ℱ control
  /-- Pointwise admissibility constraint `u(t, ω) ∈ constraint(t, ω)`. -/
  mem_constraint : ∀ t ω, control t ω ∈ constraint t ω

/-- Controlled multidimensional predictable Lipschitz SDE coefficient data
`dX_t = drift(t, ω, X_t, u_t) dt + ∑ j, diff(t, ω, X_t, u_t, j) dW^j_t`. -/
structure ControlledMultiSDEData (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω)
    (d m : ℕ) (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] where
  /-- Controlled drift field `(t, ω, x, u) ↦ b(t, ω, x, u) ∈ ℝ^d`. -/
  drift : ℝ≥0 → Ω → MultiState d → U → MultiState d
  /-- Controlled diffusion columns `(t, ω, x, u, j) ↦ σ_j(t, ω, x, u)`. -/
  diff : ℝ≥0 → Ω → MultiState d → U → Fin m → MultiState d
  /-- Uniform spatial Lipschitz constant for `drift`. -/
  driftLip : ℝ≥0
  /-- Uniform spatial Lipschitz constant for each diffusion column. -/
  diffLip : ℝ≥0
  /-- Uniform spatial Lipschitz bound for `drift`. -/
  drift_lipschitz : ∀ t ω u, LipschitzWith driftLip (fun x ↦ drift t ω x u)
  /-- Uniform spatial Lipschitz bound for each diffusion column. -/
  diff_lipschitz : ∀ t ω u j, LipschitzWith diffLip (fun x ↦ diff t ω x u j)
  /-- Predictability under composition with any strongly predictable state and control pair. -/
  drift_predictable : ∀ {X : ℝ≥0 → Ω → MultiState d} {u : ℝ≥0 → Ω → U},
    IsStronglyPredictable ℱ X → IsStronglyPredictable ℱ u →
    StronglyMeasurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω ↦ drift z.1 z.2 (X z.1 z.2) (u z.1 z.2))
  /-- Predictability of each diffusion column under any predictable state and control pair. -/
  diff_predictable : ∀ {X : ℝ≥0 → Ω → MultiState d} {u : ℝ≥0 → Ω → U},
    IsStronglyPredictable ℱ X → IsStronglyPredictable ℱ u → ∀ j : Fin m,
    StronglyMeasurable[ℱ.predictable]
      (fun z : ℝ≥0 × Ω ↦ diff z.1 z.2 (X z.1 z.2) (u z.1 z.2) j)
  /-- Local `L²` integrability of `drift(t, ω, 0, u(t, ω))` for every predictable control `u`. -/
  drift_zero_memLp : ∀ (T : ℝ≥0) {u : ℝ≥0 → Ω → U}, IsStronglyPredictable ℱ u →
    MemLp (fun z : ℝ≥0 × Ω ↦ drift z.1 z.2 0 (u z.1 z.2)) 2 (trimMeasureT (μ := μ) T ℱ)
  /-- Local `L²` integrability of `diff(t, ω, 0, u(t, ω), j)` for every predictable control `u`. -/
  diff_zero_memLp : ∀ (T : ℝ≥0) {u : ℝ≥0 → Ω → U}, IsStronglyPredictable ℱ u → ∀ j : Fin m,
    MemLp (fun z : ℝ≥0 × Ω ↦ diff z.1 z.2 0 (u z.1 z.2) j) 2 (trimMeasureT (μ := μ) T ℱ)

/-- Specialize controlled SDE data along a fixed strongly predictable control `u`. -/
def ControlledMultiSDEData.toNonautonomousData
    (C : ControlledMultiSDEData ℱ μ d m U)
    {u : ℝ≥0 → Ω → U} (hu : IsStronglyPredictable ℱ u) :
    NonautonomousMultiSDEData ℱ μ d m where
  drift t ω x := C.drift t ω x (u t ω)
  diff t ω x j := C.diff t ω x (u t ω) j
  driftLip := C.driftLip
  diffLip := C.diffLip
  drift_lipschitz t ω := C.drift_lipschitz t ω (u t ω)
  diff_lipschitz t ω j := C.diff_lipschitz t ω (u t ω) j
  drift_predictable hX := C.drift_predictable hX hu
  diff_predictable hX j := C.diff_predictable hX hu j
  drift_zero_memLp T := C.drift_zero_memLp T hu
  diff_zero_memLp T j := C.diff_zero_memLp T hu j

/-- Global strong solution predicate for a controlled multidimensional SDE driven by an
admissible control `u`. -/
def IsGlobalControlledSDESolution {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (C : ControlledMultiSDEData ℱ μ d m U)
    {constraint : ℝ≥0 → Ω → Set U}
    (u : AdmissibleControl ℱ U constraint)
    (X₀ : Ω → MultiState d)
    (X : ℝ≥0 → Ω → MultiState d) : Prop :=
  IsGlobalMultiSDESolution hW (C.toNonautonomousData u.predictable) X₀ X

/-- **Global existence and pathwise uniqueness for controlled multidimensional SDEs (`4.01`):**
For any orthogonal filtered Brownian system `(W, ℱ, μ)`, any controlled Lipschitz SDE data `C`,
any strongly predictable admissible control `u`, and any `ℱ₀`-measurable `L²` initial state `X₀`,
there exists a globally path-continuous strong solution `X : ℝ≥0 → Ω → MultiState d` on `[0, ∞)`,
unique up to indistinguishability.

Adapted from [mathfin2026calculus]: differs from `GlobalWienerSDE` by parameterizing predictable
`d`-dimensional nonautonomous SDE coefficients by an admissible strongly predictable control `u`
and specializing via `ControlledMultiSDEData.toNonautonomousData`. -/
@[main_result, cite mathfin2026calculus "Controlled multidimensional global SDE interface"
  (relation := adapted)]
theorem existsUnique_controlled_multi_sde {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (C : ControlledMultiSDEData ℱ μ d m U)
    {constraint : ℝ≥0 → Ω → Set U}
    (u : AdmissibleControl ℱ U constraint)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ) :
    ∃ X : ℝ≥0 → Ω → MultiState d,
      IsGlobalControlledSDESolution hW C u X₀ X ∧
      ∀ Y : ℝ≥0 → Ω → MultiState d, IsGlobalControlledSDESolution hW C u X₀ Y →
        ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, Y t ω = X t ω :=
  existsUnique_global_multi_nonautonomous_sde hW (C.toNonautonomousData u.predictable) hX₀ hX₀_mem

/-- **Exponential `L²` moment bound for controlled multidimensional SDEs (`4.01`):**
For any finite horizon `[0, T]` and any controlled strong solution driven by an admissible control
`u`, `𝔼‖X_t‖²` obeys an explicit exponential Grönwall bound in terms of `X₀` and the `L²` anchor
norms of `drift(·, ·, 0, u)` and `diff(·, ·, 0, u, j)`. -/
@[folklore]
theorem controlled_multi_sde_l2_moment_bound {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (C : ControlledMultiSDEData ℱ μ d m U)
    {constraint : ℝ≥0 → Ω → Set U}
    (u : AdmissibleControl ℱ U constraint)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T (C.toNonautonomousData u.predictable) X₀ X bZ HZ) :
    ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂μ ≤
      (3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) +
        6 * ((T : ℝ) *
              ∫ z, ‖C.drift z.1 z.2 0 (u.control z.1 z.2)‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) +
          ∑ j : Fin m,
            ∫ z, ‖C.diff z.1 z.2 0 (u.control z.1 z.2) j‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ))) *
        Real.exp (6 * ((T : ℝ) * (C.driftLip : ℝ) ^ 2 + (m : ℝ) * (C.diffLip : ℝ) ^ 2) * t) :=
  multi_sde_l2_moment_bound hW T (C.toNonautonomousData u.predictable) hX₀ hX₀_mem hX

end OptimizationDynamics.Probability.Multidim
