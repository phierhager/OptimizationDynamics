/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MobiusPricing.Basic
public import OptimizationDynamics.Dynamics.TransportDamping.Basic
public import OptimizationDynamics.PDE.Viscosity.Strip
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
import Mathlib.Tactic.ReduceModChar

/-!
# Typewise Riemannian geometry for scalar pricing profiles

The metric is specified by its inverse weight on the feasible region.
Uniform positivity, boundedness and price regularity are the assumptions
used in metric viscosity comparison.
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter Topology PDE.Viscosity TransportDamping

/-- The feasible prices `K = {(c, z) : 0 ≤ c ≤ 1, μ(c) ≤ z ≤ μ(1)}`. -/
def feasibleRegion (μ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ μ q.1 ≤ q.2 ∧ q.2 ≤ μ 1}

/-- **Assumption 2 (typewise Riemannian metric)**, with explicit constants.  The weight `φ = 1/g`
is the inverse of a metric `g(c, z) dz²` on the price line of each type `c`; since prices are
one-dimensional, every such metric is the Hessian of a typewise mirror map
(`mirrorFlow_iff_hessianMetricFlow`). -/
structure SeparableMetric (μ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (φmin φmax L : ℝ) : Prop where
  /-- continuity on the feasible prices -/
  cont : ContinuousOn (fun q : ℝ × ℝ ↦ φ q.1 q.2) (feasibleRegion μ)
  /-- positive lower bound -/
  min_pos : 0 < φmin
  lower : ∀ c ∈ Icc (0 : ℝ) 1, ∀ z, μ c ≤ z → z ≤ μ 1 → φmin ≤ φ c z
  /-- upper bound -/
  upper : ∀ c ∈ Icc (0 : ℝ) 1, ∀ z, μ c ≤ z → z ≤ μ 1 → φ c z ≤ φmax
  /-- Lipschitz in the price -/
  lip_nonneg : 0 ≤ L
  lip : ∀ c ∈ Icc (0 : ℝ) 1, ∀ z' z, μ c ≤ z' → z' ≤ z → z ≤ μ 1 →
    |φ c z - φ c z'| ≤ L * (z - z')
  /-- the restoring term `φ(c,z)(z − μ(c))` is strictly increasing on the feasible prices -/
  damp : ∀ c ∈ Icc (0 : ℝ) 1, ∀ z' z, μ c ≤ z' → z' < z → z ≤ μ 1 →
    φ c z' * (z' - μ c) < φ c z * (z - μ c)

/-- The restoring term is weakly increasing on the feasible prices. -/
theorem SeparableMetric.damp_le {μ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {φmin φmax L : ℝ}
    (hφ : SeparableMetric μ φ φmin φmax L) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {z' z : ℝ}
    (h1 : μ c ≤ z') (h2 : z' ≤ z) (h3 : z ≤ μ 1) :
    φ c z' * (z' - μ c) ≤ φ c z * (z - μ c) := by
  rcases h2.lt_or_eq with h2 | rfl
  · exact (hφ.damp c hc z' z h1 h2 h3).le
  · exact le_rfl

/-- A restoring term that increases at a uniform rate `κ > 0` is strictly increasing. -/
theorem damp_of_rate {μ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ c ∈ Icc (0 : ℝ) 1, ∀ z' z, μ c ≤ z' → z' ≤ z → z ≤ μ 1 →
      κ * (z - z') ≤ φ c z * (z - μ c) - φ c z' * (z' - μ c)) :
    ∀ c ∈ Icc (0 : ℝ) 1, ∀ z' z, μ c ≤ z' → z' < z → z ≤ μ 1 →
      φ c z' * (z' - μ c) < φ c z * (z - μ c) := by
  intro c hc z' z h1 h2 h3
  have := h c hc z' z h1 h2.le h3
  have := mul_pos hκ (sub_pos.2 h2)
  linarith

/-- The Euclidean geometry `φ ≡ 1` satisfies Assumption 2, with `φmin = φmax = 1` and `L = 0`. -/
theorem separableMetric_one {μ : ℝ → ℝ} : SeparableMetric μ (fun _ _ ↦ 1) 1 1 0 where
  cont := continuousOn_const
  min_pos := one_pos
  lower := fun _ _ _ _ _ ↦ le_rfl
  upper := fun _ _ _ _ _ ↦ le_rfl
  lip_nonneg := le_rfl
  lip := fun _ _ z' z _ hz _ ↦ by simp
  damp := fun _ _ z' z _ _ _ ↦ by linarith

/-- **Metric subsolution** of `(GF_φ)`. -/
def IsMetricSub (φ : ℝ → ℝ → ℝ) (A B μ : ℝ → ℝ) (T : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ ψ ψt ψc : ℝ → ℝ → ℝ, ∀ t c : ℝ, t ∈ Ioc (0 : ℝ) T → c ∈ Ico (0 : ℝ) 1 →
    (∀ s x : ℝ, HasDerivAt (fun σ ↦ ψ σ x) (ψt s x) s) →
    (∀ s x : ℝ, HasDerivAt (fun y ↦ ψ s y) (ψc s x) x) →
    Continuous (fun q : ℝ × ℝ ↦ ψt q.1 q.2) →
    Continuous (fun q : ℝ × ℝ ↦ ψc q.1 q.2) →
    IsMaxOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - ψ q.1 q.2) ((strip T 0 1)) (t, c) →
    (μ c < v t c →
      0 < ψc t c ∧ ψt t c + φ c (v t c) * singularH A B μ c (v t c) (ψc t c) ≤ 0) ∧
    (v t c ≤ μ c → ψt t c ≤ φ c (μ c) * A c)

/-- **Metric supersolution** of `(GF_φ)`. -/
def IsMetricSuper (φ : ℝ → ℝ → ℝ) (A B μ : ℝ → ℝ) (T : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ ψ ψt ψc : ℝ → ℝ → ℝ, ∀ t c : ℝ, t ∈ Ioc (0 : ℝ) T → c ∈ Ico (0 : ℝ) 1 →
    (∀ s x : ℝ, HasDerivAt (fun σ ↦ ψ σ x) (ψt s x) s) →
    (∀ s x : ℝ, HasDerivAt (fun y ↦ ψ s y) (ψc s x) x) →
    Continuous (fun q : ℝ × ℝ ↦ ψt q.1 q.2) →
    Continuous (fun q : ℝ × ℝ ↦ ψc q.1 q.2) →
    IsMinOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - ψ q.1 q.2) ((strip T 0 1)) (t, c) →
    0 < ψc t c → 0 ≤ ψt t c + φ c (v t c) * singularH A B μ c (v t c) (ψc t c)

/-- **Metric solution**: both. -/
def IsMetricSolution (φ : ℝ → ℝ → ℝ) (A B μ : ℝ → ℝ) (T : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  IsMetricSub φ A B μ T v ∧ IsMetricSuper φ A B μ T v

/-- **The solution of `(GF_φ)` from `b`.** -/
def PricingGame.IsMetricSolution (G : PricingGame) (φ : ℝ → ℝ → ℝ) (b : ℝ → ℝ)
    (β : ℝ → ℝ → ℝ) : Prop :=
  (∀ c ∈ Icc (0 : ℝ) 1, β 0 c = b c) ∧
  ∀ T : ℝ, 0 ≤ T →
    ContinuousOn (fun q : ℝ × ℝ ↦ β q.1 q.2) ((strip T 0 1)) ∧
    (∀ t ∈ Icc (0 : ℝ) T, β t 1 = G.μ 1) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ c ∈ Icc (0 : ℝ) 1, G.μ c ≤ β t c ∧ β t c ≤ G.μ 1) ∧
    OptimizationDynamics.Game.MobiusPricing.IsMetricSolution φ G.A G.B G.μ T β

/-- **The comparison principle for `(GF_φ)`** on every horizon: an upper semicontinuous metric
subsolution below the cap and a lower semicontinuous metric supersolution between the anchor and
the cap, ordered at `t = 0` and at `c = 1`, are ordered on `[0,T] × [0,1]`. -/
def PricingGame.MetricComparison (G : PricingGame) (φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ v w : ℝ → ℝ → ℝ,
    UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) ((strip T 0 1)) →
    LowerSemicontinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2) ((strip T 0 1)) →
    (∀ q ∈ (strip T 0 1), v q.1 q.2 ≤ G.μ 1) →
    (∀ q ∈ (strip T 0 1), G.μ q.2 ≤ w q.1 q.2 ∧ w q.1 q.2 ≤ G.μ 1) →
    IsMetricSub φ G.A G.B G.μ T v → IsMetricSuper φ G.A G.B G.μ T w →
    (∀ c ∈ Icc (0 : ℝ) 1, v 0 c ≤ w 0 c) → (∀ t ∈ Icc (0 : ℝ) T, v t 1 ≤ w t 1) →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ c ∈ Icc (0 : ℝ) 1, v t c ≤ w t c

end OptimizationDynamics.Game.MobiusPricing
