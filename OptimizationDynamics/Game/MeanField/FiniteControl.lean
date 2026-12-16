/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.FinitePotential
import Mathlib.Analysis.Calculus.FDeriv.Mul
import OptimizationDynamics.Meta.Provenance

/-!
# Finite discounted mean-field planning and marginal costs

The planner minimizes the actual aggregate running cost on discounted
occupancies. Differentiating the population cost includes the externality term.
The resulting marginal-cost game has the social objective as its potential.
Compactness constructs a social minimum and a realizing stationary policy;
convexity identifies all planner minima with the corrected game's equilibria.

This is optimization of finite discounted occupancies with population-independent
transitions. It is not a continuous-state stochastic mean-field control theorem.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace OptimizationDynamics.FiniteMeanFieldGame

variable {S : Type*} {A : S → Type*} [Fintype S] (G : FiniteMeanFieldGame S A)

/-- The population component of the social cost, including every agent's coupling cost. -/
def socialPopulationCost (m : S → ℝ) : ℝ := ∑ s, m s * G.coupling m s

/-- The derivative formula for the social population cost: direct cost plus externality. -/
def socialCostDerivative (D : (S → ℝ) →L[ℝ] (S → ℝ)) (m : S → ℝ) :
    StrongDual ℝ (S → ℝ) :=
  G.couplingFunctional m + ∑ s, m s •
    ((ContinuousLinearMap.proj s : (S → ℝ) →L[ℝ] ℝ).comp D)

/-- The social derivative acts by direct coupling cost and the derivative externality. -/
theorem socialCostDerivative_apply (D : (S → ℝ) →L[ℝ] (S → ℝ)) (m h : S → ℝ) :
    G.socialCostDerivative D m h = ∑ s, (G.coupling m s * h s + m s * (D h) s) := by
  simp [socialCostDerivative, couplingFunctional_apply, sum_add_distrib]

/-- The product rule computes the derivative of the actual aggregate population
cost from the derivative of the given coupling map. -/
@[main_result, folklore]
theorem hasFDerivAt_socialPopulationCost {m : S → ℝ}
    {D : (S → ℝ) →L[ℝ] (S → ℝ)} (hG : HasFDerivAt G.coupling D m) :
    HasFDerivAt G.socialPopulationCost (G.socialCostDerivative D m) m := by
  have h := HasFDerivAt.fun_sum (u := univ) fun s _ ↦
    ((ContinuousLinearMap.proj s).hasFDerivAt (x := m)).mul
      ((ContinuousLinearMap.proj s).hasFDerivAt.comp m hG)
  convert! h using 1
  ext v
  simp [socialCostDerivative_apply, mul_comm, sum_add_distrib, add_comm]

variable [DecidableEq S]

/-- The corrected game whose population costs are the social directional derivatives
in unit-coordinate directions. Its transition and base-cost data are unchanged. -/
def marginalCostGame (D : (S → ℝ) → (S → ℝ) →L[ℝ] (S → ℝ)) : FiniteMeanFieldGame S A :=
  { G with coupling := fun m s ↦ G.socialCostDerivative (D m) m (Pi.single s 1) }

/-- The marginal population cost is the individual running cost plus the
externality imposed on the rest of the population. -/
@[main_result, folklore]
theorem marginalCostGame_coupling (D : (S → ℝ) → (S → ℝ) →L[ℝ] (S → ℝ))
    (m : S → ℝ) (s : S) :
    (G.marginalCostGame D).coupling m s = G.coupling m s +
      ∑ t, m t * (D m (Pi.single s 1)) t := by
  simp [marginalCostGame, socialCostDerivative, couplingFunctional_apply, Pi.single_apply, mul_ite]

/-- The marginal-cost game's population functional is exactly the computed social derivative. -/
theorem couplingFunctional_marginalCostGame
    (D : (S → ℝ) → (S → ℝ) →L[ℝ] (S → ℝ)) (m : S → ℝ) :
    (G.marginalCostGame D).couplingFunctional m = G.socialCostDerivative (D m) m := by
  ext h
  rw [couplingFunctional_apply]
  change (∑ s, G.socialCostDerivative (D m) m (Pi.single s 1) * h s) = _
  calc
    _ = ∑ s, G.socialCostDerivative (D m) m (Pi.single s (h s)) := by
      refine sum_congr rfl fun s _ ↦ ?_
      have hs : Pi.single s (h s) = h s • (Pi.single s 1 : S → ℝ) := by
        rw [← Pi.single_smul]
        simp only [smul_eq_mul, mul_one]
      rw [hs, map_smul, smul_eq_mul, mul_comm]
    _ = G.socialCostDerivative (D m) m (∑ s, Pi.single s (h s)) := (map_sum _ _ _).symm
    _ = G.socialCostDerivative (D m) m h := by rw [univ_sum_single]

variable [∀ s, Fintype (A s)]

/-- The planner's actual aggregate discounted occupancy cost. -/
def socialObjective (x : (s : S) → A s → ℝ) : ℝ := G.objective (population x) x

/-- The corrected game's scalar potential is the original planner cost. -/
theorem potentialObjective_marginalCostGame
    (D : (S → ℝ) → (S → ℝ) →L[ℝ] (S → ℝ)) :
    (G.marginalCostGame D).potentialObjective G.socialPopulationCost = G.socialObjective := rfl

/-- Convex social costs identify the actual planner minima with equilibria of
the marginal-cost game, rather than equilibria of the uncorrected game. -/
@[main_result, folklore]
theorem isMinOn_socialObjective_iff_equilibrium_marginalCostGame
    (D : (S → ℝ) → (S → ℝ) →L[ℝ] (S → ℝ)) {μ : S → ℝ}
    {x : (s : S) → A s → ℝ} (hx : G.base.IsOccupancy μ x)
    (hc : ConvexOn ℝ {y | G.base.IsOccupancy μ y} G.socialObjective)
    (hG : HasFDerivAt G.coupling (D (population x)) (population x)) :
    IsMinOn G.socialObjective {y | G.base.IsOccupancy μ y} x ↔
      (G.marginalCostGame D).IsEquilibrium μ x := by
  have hd := G.hasFDerivAt_socialPopulationCost hG
  rw [← G.couplingFunctional_marginalCostGame D] at hd
  exact ((G.marginalCostGame D).isEquilibrium_iff_isMinOn_potentialObjective
    (Φ := G.socialPopulationCost) hx hc hd).symm

variable [∀ s, Nonempty (A s)]

/-- The actual finite discounted social objective attains a minimum at the
occupancy of a stationary policy. Differentiable coupling also makes this policy
an equilibrium of the correctly differentiated marginal-cost game; convexity is
unnecessary for this existence result. -/
@[main_result, folklore]
theorem exists_social_minimizer_policy
    (D : (S → ℝ) → (S → ℝ) →L[ℝ] (S → ℝ)) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (hG : ∀ x, G.base.IsOccupancy μ x →
      HasFDerivAt G.coupling (D (population x)) (population x)) :
    ∃ π : StationaryPolicy S A,
      IsMinOn G.socialObjective {y | G.base.IsOccupancy μ y} (G.base.occupancy π μ) ∧
        (G.marginalCostGame D).IsEquilibrium μ (G.base.occupancy π μ) := by
  have hd (x) (hx : (G.marginalCostGame D).base.IsOccupancy μ x) :=
    G.hasFDerivAt_socialPopulationCost (hG x hx)
  simp only [← couplingFunctional_marginalCostGame G D] at hd
  obtain ⟨π, hmin, heq, _⟩ := (G.marginalCostGame D).exists_potential_equilibrium_policy hμ hd
  exact ⟨π, hmin, heq⟩

end OptimizationDynamics.FiniteMeanFieldGame
