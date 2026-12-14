/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import OptimizationDynamics.Dynamics.TransportDamping.Floor
public import OptimizationDynamics.PDE.Viscosity.Strip
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.PDE.TransportDamping.Barriers

/-!
# Exponential error decay for transport–damping

A positive lower bound on damping relative to the stationary slope
gives an exponential uniform error envelope.
-/

public section

namespace OptimizationDynamics.TransportDamping

open Set Filter Topology

open PDE.Viscosity

/-- A lower bound `κ` on the damping gain at the stationary slope gives a uniform error
factor `exp(-κ t)`, which decays exponentially when `κ > 0`. The stationary profile and the
initial and boundary conditions are those of the clipped-barrier comparison estimate. The bound
differs from [bichler2026] by using a slope clamp and a uniform lower bound on the damping gain. -/
@[main_result, cite bichler2026 "Theorem 1(ii), scalar barrier argument" (relation := adapted),
  convergence (problem := transportDamping) (algorithm := transportDampingFlow) (mode :=
    lastIterate)
    (rate := "e^(-κ t) sup-norm error factor")]
theorem uniform_error_exponential_decay
    {A B μ V s Ds : ℝ → ℝ} {ℓ T a b κ E : ℝ}
    (hAc : ContinuousOn A (Icc a b)) (hBc : Continuous B) (hμc : Continuous μ)
    (hVc : Continuous V) (hsc : Continuous s)
    (hB : ∀ c ∈ Ico a b, 0 < B c) (hℓ : 0 < ℓ)
    (hA : ∀ c ∈ Ico a b, 0 ≤ A c)
    (hs : ∀ c ∈ Ico a b, HasDerivAt s (Ds c) c)
    (heq : ∀ c ∈ Ico a b, A c * Ds c = B c * (s c - μ c))
    (hfl : ∀ c ∈ Ico a b, ℓ * B c ≤ Ds c)
    (hκ : ∀ c ∈ Ico a b, κ * Ds c ≤ B c)
    (hV : IsStripSupersolution (floorHamiltonian ℓ A B μ) T a b (fun _ c ↦ V c))
    (hVb : V b = μ b) (hsb : s b = μ b)
    {u : ℝ → ℝ → ℝ}
    (huc : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (strip T a b))
    (hsol : IsStripSolution (floorHamiltonian ℓ A B μ) T a b u)
    (hub : ∀ t ∈ Icc 0 T, u t b = μ b)
    (hu0 : ∀ c ∈ Icc a b, μ c ≤ u 0 c ∧ u 0 c ≤ V c)
    (hE : 0 ≤ E) (herr0 : ∀ c ∈ Icc a b, |u 0 c - s c| ≤ E) :
    ∀ t ∈ Icc 0 T, ∀ c ∈ Icc a b, |u t c - s c| ≤ E * Real.exp (-κ * t) := by
  let e : ℝ → ℝ := fun t ↦ E * Real.exp (-κ * t)
  have hec : Continuous e := by fun_prop
  have hed (t : ℝ) : HasDerivAt e (-κ * e t) t := by
    have hh := (((hasDerivAt_id t).const_mul (-κ)).exp.const_mul E)
    exact hh.congr_deriv (by simp [e]; ring)
  have he0 (t : ℝ) : 0 ≤ e t := mul_nonneg hE (Real.exp_pos _).le
  refine uniform_error_le_of_decay_envelope hAc hBc hμc hVc hsc hB hℓ hA hs heq hfl
    hV hVb hsb hec.continuousOn (fun t _ ↦ hed t) (fun t _ ↦ he0 t)
    ?_ huc hsol hub hu0 ?_
  · intro t _ c hc _
    calc
      -(-κ * e t) * Ds c = (κ * Ds c) * e t := by ring
      _ ≤ B c * e t := mul_le_mul_of_nonneg_right (hκ c hc) (he0 t)
  · simpa [e] using herr0

end OptimizationDynamics.TransportDamping
