/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Well-posedness of Bregman prox steps

The prox step of a Bregman regularizer `ψ` at a center `x` with dual input `g` minimizes the
*prox objective* `u ↦ g u + D(u, x)` over a feasible set `s`. This file gives conditions under which
minimizers exist, are unique, and satisfy the first-order optimality condition, and constructs a
`ProxOracle` from minimizers.

## Main definitions

* `BregmanRegularizer.proxObjective ψ x g`: the prox objective `u ↦ g u + D(u, x)`.
* `BregmanRegularizer.HasProxMinimizersOn ψ s`: every prox objective with feasible center has a
  minimizer over `s`.
* `BregmanRegularizer.ProxFirstOrderOn ψ s`: every such minimizer satisfies the first-order
  optimality condition.
* `ProxOracle.ofMinimizers s ψ h`: the prox oracle choosing a minimizer of each prox objective.

## Main results

* `BregmanRegularizer.hasProxMinimizersOn_of_isClosed_of_coercive`,
  `BregmanRegularizer.hasProxMinimizersOn_of_isCompact`: existence of minimizers (Weierstrass).
* `BregmanRegularizer.eq_of_isMinOn_proxObjective`: uniqueness for strictly convex potentials.
* `BregmanRegularizer.proxFirstOrderOn_of_hasFDerivWithinAt`: on a convex set, minimizers satisfy
  the first-order condition when the designated gradient is the derivative of the potential.
* `ProxOracle.firstOrderOptimal_ofMinimizers`: the oracle built from minimizers is first-order
  optimal, so that `ProxOracle.prox_inequality` applies to it.
-/

@[expose] public section

open Filter Set

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace BregmanRegularizer

variable (ψ : BregmanRegularizer E) {s : Set E}

/-- The *prox objective* `u ↦ g u + D(u, x)` minimized by the Bregman prox step at the center `x`
with dual input `g`. -/
def proxObjective (x : E) (g : StrongDual ℝ E) (u : E) : ℝ :=
  g u + ψ.divergence u x

/-- Every prox objective with a center in `s` has a minimizer over `s`. -/
def HasProxMinimizersOn (s : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ g : StrongDual ℝ E, ∃ y ∈ s, IsMinOn (ψ.proxObjective x g) s y

/-- Every minimizer `y ∈ s` of a prox objective with center `x ∈ s` satisfies the first-order
optimality condition `0 ≤ (g + ψ' y - ψ' x) (u - y)` for `u ∈ s`. -/
def ProxFirstOrderOn (s : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ g : StrongDual ℝ E, ∀ ⦃y⦄, y ∈ s → IsMinOn (ψ.proxObjective x g) s y →
    ∀ ⦃u⦄, u ∈ s → 0 ≤ (g + ψ.gradient y - ψ.gradient x) (u - y)

variable {ψ}

/-- **Existence of prox steps (Weierstrass).** On a closed set, prox objectives that are continuous
on `s` and coercive (eventually above their value at the center, along the cocompact filter) have
minimizers. -/
theorem hasProxMinimizersOn_of_isClosed_of_coercive (hs : IsClosed s)
    (hcont : ∀ ⦃x⦄, x ∈ s → ∀ g, ContinuousOn (ψ.proxObjective x g) s)
    (hcoer : ∀ ⦃x⦄, x ∈ s → ∀ g,
      ∀ᶠ y in cocompact E ⊓ 𝓟 s, ψ.proxObjective x g x ≤ ψ.proxObjective x g y) :
    ψ.HasProxMinimizersOn s :=
  fun _ hx g ↦ (hcont hx g).exists_isMinOn' hs hx (hcoer hx g)

/-- **Existence of prox steps on compact sets.** If `s` is compact and the potential is continuous
on `s`, every prox objective has a minimizer over `s`. -/
theorem hasProxMinimizersOn_of_isCompact (hs : IsCompact s)
    (hψ : ContinuousOn ψ.potential s) : ψ.HasProxMinimizersOn s := by
  intro x hx g
  refine hs.exists_isMinOn ⟨x, hx⟩ ?_
  have hlin : Continuous fun u ↦ g u - ψ.gradient x (u - x) := by fun_prop
  have : ψ.proxObjective x g = fun u ↦ ψ.potential u + (g u - ψ.gradient x (u - x)) -
      ψ.potential x := by
    ext u
    simp only [proxObjective, divergence]
    ring
  rw [this]
  exact (hψ.add hlin.continuousOn).sub continuousOn_const

/-- The prox objective is the potential plus an affine function. -/
theorem proxObjective_eq (x : E) (g : StrongDual ℝ E) :
    ψ.proxObjective x g = ψ.potential +
      fun u ↦ (g - ψ.gradient x) u + (ψ.gradient x x - ψ.potential x) := by
  ext u
  simp only [proxObjective, divergence, Pi.add_apply, sub_apply, map_sub]
  ring

/-- If the potential is strictly convex on `s`, so is every prox objective. -/
theorem strictConvexOn_proxObjective (hψ : StrictConvexOn ℝ s ψ.potential) (x : E)
    (g : StrongDual ℝ E) : StrictConvexOn ℝ s (ψ.proxObjective x g) := by
  rw [proxObjective_eq]
  exact hψ.add_convexOn (((g - ψ.gradient x).toLinearMap.convexOn hψ.1).add_const _)

/-- **Uniqueness of prox steps.** A strictly convex prox objective has at most one minimizer over
`s`. -/
theorem eq_of_isMinOn_proxObjective {x : E} {g : StrongDual ℝ E} {y z : E}
    (hstrict : StrictConvexOn ℝ s (ψ.proxObjective x g)) (hy : y ∈ s) (hz : z ∈ s)
    (hminy : IsMinOn (ψ.proxObjective x g) s y) (hminz : IsMinOn (ψ.proxObjective x g) s z) :
    y = z :=
  hstrict.eq_of_isMinOn hminy hminz hy hz

/-- The derivative of the prox objective at `y` is `g + ψ' y - ψ' x` if `ψ' y` is the derivative
of the potential at `y` (within `s`). -/
theorem hasFDerivWithinAt_proxObjective {x y : E} (g : StrongDual ℝ E)
    (hψ : HasFDerivWithinAt ψ.potential (ψ.gradient y) s y) :
    HasFDerivWithinAt (ψ.proxObjective x g) (g + ψ.gradient y - ψ.gradient x) s y := by
  have h := ((g.hasFDerivWithinAt.add hψ).sub_const (ψ.potential x)).sub
    ((ψ.gradient x).hasFDerivWithinAt.sub_const (ψ.gradient x x))
  convert h using 1
  ext u
  simp [proxObjective, divergence, map_sub]
  ring

/-- **First-order condition of prox steps.** If `s` is convex and the designated gradient is the
derivative of the potential within `s` at every point of `s`, every minimizer of a prox objective
satisfies the first-order optimality condition. -/
theorem proxFirstOrderOn_of_hasFDerivWithinAt (hs : Convex ℝ s)
    (hψ : ∀ y ∈ s, HasFDerivWithinAt ψ.potential (ψ.gradient y) s y) :
    ψ.ProxFirstOrderOn s := by
  intro x _ g y hy hmin u hu
  exact hmin.isLocalMinOn.hasFDerivWithinAt_nonneg (hasFDerivWithinAt_proxObjective g (hψ y hy))
    (sub_mem_posTangentConeAt_of_segment_subset (hs.segment_subset hy hu))

end BregmanRegularizer

namespace ProxOracle

open Classical in
/-- The prox oracle that chooses a minimizer of each prox objective over `s` (and returns the
center when it is not feasible). -/
noncomputable def ofMinimizers (s : Set E) (ψ : BregmanRegularizer E)
    (h : ψ.HasProxMinimizersOn s) : ProxOracle E where
  feasible := s
  regularizer := ψ
  prox x g := if hx : x ∈ s then (h hx g).choose else x
  prox_mem x hx g := by
    rw [dite_eq_left hx]
    exact (h hx g).choose_spec.1
  prox_le x hx g u hu := by
    rw [dite_eq_left hx]
    exact (h hx g).choose_spec.2 hu

variable {s : Set E} {ψ : BregmanRegularizer E} (h : ψ.HasProxMinimizersOn s)

@[simp]
theorem ofMinimizers_feasible : (ofMinimizers s ψ h).feasible = s := rfl

@[simp]
theorem ofMinimizers_regularizer : (ofMinimizers s ψ h).regularizer = ψ := rfl

theorem ofMinimizers_prox {x : E} (hx : x ∈ s) (g : StrongDual ℝ E) :
    (ofMinimizers s ψ h).prox x g = (h hx g).choose := by
  classical
  exact dite_eq_left hx

/-- The prox steps of `ofMinimizers` minimize the prox objective. -/
theorem isMinOn_ofMinimizers_prox {x : E} (hx : x ∈ s) (g : StrongDual ℝ E) :
    IsMinOn (ψ.proxObjective x g) s ((ofMinimizers s ψ h).prox x g) := by
  rw [ofMinimizers_prox h hx]
  exact (h hx g).choose_spec.2

/-- The oracle built from minimizers is first-order optimal whenever all minimizers satisfy the
first-order condition. -/
theorem firstOrderOptimal_ofMinimizers (hfo : ψ.ProxFirstOrderOn s) :
    (ofMinimizers s ψ h).FirstOrderOptimal := by
  intro x hx g u hu
  exact hfo hx g ((ofMinimizers s ψ h).prox_mem hx g) (isMinOn_ofMinimizers_prox h hx g) hu

/-- **Well-posed prox oracles.** On a convex set on which the potential has the designated
gradient as derivative, the oracle built from minimizers is first-order optimal. -/
@[main_result, folklore]
theorem firstOrderOptimal_ofMinimizers_of_hasFDerivWithinAt (hs : Convex ℝ s)
    (hψ : ∀ y ∈ s, HasFDerivWithinAt ψ.potential (ψ.gradient y) s y) :
    (ofMinimizers s ψ h).FirstOrderOptimal :=
  firstOrderOptimal_ofMinimizers h (BregmanRegularizer.proxFirstOrderOn_of_hasFDerivWithinAt hs hψ)

end ProxOracle

end OptimizationDynamics
