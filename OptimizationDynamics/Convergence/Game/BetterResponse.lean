/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Potential
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Better-response dynamics in finite potential games

A *better-response path* moves, at every step, from the current profile to a feasible unilateral
deviation that strictly lowers the deviating player's loss, unless the current profile is a Nash
equilibrium, in which case it stays put. In a game with finitely many profiles and an ordinal
potential, every better-response path reaches a Nash equilibrium after finitely many steps and
stays there ([monderer1996]; source not checked).

## Main results

* `Game.IsOrdinalPotential.finite_improvement_property`: better-response paths of
  finite ordinal potential games converge in finitely many steps to a Nash equilibrium.

## References

* [monderer1996] (source not checked)
-/

public section

namespace OptimizationDynamics.Game

variable {ι : Type*} {E : ι → Type*} {G : Game ι E} [DecidableEq ι] {Φ : (∀ i, E i) → ℝ}

/-- **Better-response dynamics converge in finite potential games** ([monderer1996]; source not
checked). In a game with finitely many feasible profiles and an ordinal potential, consider a path
`a` starting at a feasible profile such that each step is an improvement step, unless the current
profile is a Nash equilibrium and the path stays put. Then after finitely many steps the path is
constant at a Nash equilibrium. It differs from the finite improvement property attributed to the
source (every improvement path is finite; the source was not checked) in being phrased for paths
that stay put exactly at Nash equilibria. -/
@[convergence (problem := potential) (algorithm := betterResponse) (mode := lastIterate),
  cite monderer1996 (relation := adapted)]
theorem IsOrdinalPotential.finite_improvement_property (h : G.IsOrdinalPotential Φ)
    (hfin : G.profiles.Finite) {a : ℕ → ∀ i, E i} (ha0 : a 0 ∈ G.profiles)
    (hstep : ∀ n, G.IsImprovementStep (a n) (a (n + 1)) ∨
      (G.IsNashEquilibrium (a n) ∧ a (n + 1) = a n)) :
    ∃ N, G.IsNashEquilibrium (a N) ∧ ∀ n, N ≤ n → a n = a N := by
  have hmem : ∀ n, a n ∈ G.profiles := by
    intro n
    induction n with
    | zero => exact ha0
    | succ n ih =>
      rcases hstep n with ⟨i, y, hy, heq, -⟩ | ⟨-, heq⟩
      · exact heq ▸ G.deviate_mem_profiles ih hy
      · exact heq ▸ ih
  have hnash : ∃ N, G.IsNashEquilibrium (a N) := by
    by_contra hno'
    have hno : ∀ N, ¬ G.IsNashEquilibrium (a N) := not_exists.mp hno'
    refine h.not_exists_forall_isImprovementStep hfin ⟨a, ha0, fun n ↦ ?_⟩
    rcases hstep n with hs | hs
    · exact hs
    · exact absurd hs.1 (hno n)
  obtain ⟨N, hN⟩ := hnash
  refine ⟨N, hN, fun n hn ↦ ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hno := (isNashEquilibrium_iff_not_exists_isImprovementStep (hmem N)).mp hN
    rcases hstep n with hs | hs
    · exact absurd ⟨_, ih ▸ hs⟩ hno
    · exact hs.2.trans ih

end OptimizationDynamics.Game

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Game.IsOrdinalPotential.exists_eventually_eq_isNashEquilibrium :=
  Game.IsOrdinalPotential.finite_improvement_property

@[deprecated (since := "2026-12-13")]
alias Game.IsOrdinalPotential.finiteImprovementProperty :=
  OptimizationDynamics.Game.IsOrdinalPotential.finite_improvement_property

end OptimizationDynamics
